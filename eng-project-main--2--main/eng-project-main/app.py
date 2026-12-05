"""
DailyVocab — Word of the Day & Sentence Builder  (v6)
---------------------------------------------
Zero Python dependencies: just Python 3 (standard library only).
The design uses Bootstrap 5, loaded from a CDN (needs an internet connection in your browser).
To work fully offline, put bootstrap.min.css and bootstrap.bundle.min.js in a folder called
"static" next to this file and they will be used automatically.

Run:   python3 app.py
Open:  http://127.0.0.1:8000

Features
  - Word of the day (+ prev / next / random), phonetics, pronunciation buttons
  - Write your own sentence; a checker confirms the word is used, then saves it
  - Gamification: XP, levels, daily goal, day streak, 14 badges
  - My sentences: search, favorites, edit, delete, export to CSV
  - Quiz: fill in the blank, with easy / medium / hard filters (earns XP)
  - Spaced repetition: quiz answers schedule words into a review deck
  - Weekly challenges that pay XP automatically
  - Level-up celebration animation, color themes, word difficulty badges
  - Word index with your progress

Data is stored in a local SQLite file (sentences.db) next to this script.
"""

import contextvars
import csv
import datetime
import hashlib
import hmac
import html
import http.cookies
import io
import json
import os
import random
import re
import secrets
import sqlite3
import threading
import time
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, parse_qsl, quote, urlencode, urlparse

DB_PATH = Path(__file__).with_name("sentences.db")
HOST, PORT = "127.0.0.1", 8000
MAX_LEN = 300

# ---------------------------------------------------------------- word list
# (word, phonetic, part of speech, definition, example)
# Add your own words here. The example MUST contain the word (used by the quiz).
WORDS = [
    ("ephemeral", "/ɪˈfɛm(ə)rəl/", "adjective", "Lasting for a very short time.",
     "The beauty of cherry blossoms is ephemeral, gone within a week."),
    ("serendipity", "/ˌsɛrənˈdɪpɪti/", "noun", "Finding something good by happy accident.",
     "Meeting my best friend in a rainy bus queue was pure serendipity."),
    ("petrichor", "/ˈpɛtrɪkɔːr/", "noun", "The pleasant smell of rain falling on dry ground.",
     "She opened the window and breathed in the petrichor."),
    ("luminous", "/ˈluːmɪnəs/", "adjective", "Giving off light; bright or glowing.",
     "The luminous moon lit the whole valley."),
    ("ubiquitous", "/juːˈbɪkwɪtəs/", "adjective", "Seeming to be present everywhere at once.",
     "Smartphones have become ubiquitous in modern life."),
    ("mellifluous", "/məˈlɪfluəs/", "adjective", "Sweet and smooth to hear.",
     "The singer's mellifluous voice calmed the whole room."),
    ("eloquent", "/ˈɛləkwənt/", "adjective", "Able to speak or write clearly and persuasively.",
     "Her eloquent speech moved the audience to tears."),
    ("resilient", "/rɪˈzɪliənt/", "adjective", "Able to recover quickly from difficulties.",
     "Children are often more resilient than adults expect."),
    ("labyrinth", "/ˈlæbərɪnθ/", "noun", "A complicated network of paths that is easy to get lost in.",
     "We wandered through the labyrinth of narrow streets in the old medina."),
    ("quixotic", "/kwɪkˈsɒtɪk/", "adjective", "Idealistic in a way that is impractical.",
     "His quixotic plan to plant a forest in the desert inspired many."),
    ("halcyon", "/ˈhælsiən/", "adjective", "Calm, peaceful, and happy, often of a past time.",
     "He remembered the halcyon summers of his childhood."),
    ("ineffable", "/ɪnˈɛfəbəl/", "adjective", "Too great or deep to be put into words.",
     "Standing at the edge of the ocean, she felt an ineffable peace."),
    ("pernicious", "/pərˈnɪʃəs/", "adjective", "Harmful in a gradual, hard-to-notice way.",
     "Rumours can have a pernicious effect on a small community."),
    ("candor", "/ˈkændər/", "noun", "Honesty and openness in speech.",
     "I appreciated her candor when she told me the draft needed work."),
    ("wistful", "/ˈwɪstfəl/", "adjective", "Full of quiet, longing sadness.",
     "He gave a wistful smile as the train pulled away."),
    ("gregarious", "/ɡrɪˈɡɛəriəs/", "adjective", "Enjoying the company of other people.",
     "My gregarious uncle talks to everyone at the market."),
    ("meticulous", "/məˈtɪkjələs/", "adjective", "Showing great attention to detail.",
     "The watchmaker was meticulous about every tiny gear."),
    ("nostalgia", "/nɒˈstældʒə/", "noun", "A sentimental longing for the past.",
     "The old song filled him with nostalgia for his school days."),
    ("tenacious", "/təˈneɪʃəs/", "adjective", "Holding firmly to something; persistent.",
     "A tenacious reporter, she chased the story for three years."),
    ("zenith", "/ˈzɛnɪθ/", "noun", "The highest point; the peak.",
     "The sun reached its zenith at noon."),
    ("effervescent", "/ˌɛfərˈvɛsənt/", "adjective", "Bubbly; lively and enthusiastic.",
     "Her effervescent laugh made everyone around her smile."),
    ("languid", "/ˈlæŋɡwɪd/", "adjective", "Slow, relaxed, and without energy.",
     "We spent a languid afternoon reading in the garden."),
    ("benevolent", "/bəˈnɛvələnt/", "adjective", "Kind, generous, and wishing others well.",
     "The benevolent old teacher paid for her students' books."),
    ("ambiguous", "/æmˈbɪɡjuəs/", "adjective", "Open to more than one meaning.",
     "The ending of the film was deliberately ambiguous."),
    ("catharsis", "/kəˈθɑːrsɪs/", "noun", "A release of strong emotions that brings relief.",
     "Writing in her journal gave her a sense of catharsis."),
    ("whimsical", "/ˈwɪmzɪkəl/", "adjective", "Playfully odd or fanciful.",
     "The café was decorated in a whimsical style, with teacups hanging from the ceiling."),
    ("equanimity", "/ˌɛkwəˈnɪmɪti/", "noun", "Calmness and composure, especially under stress.",
     "She handled the crisis with remarkable equanimity."),
    ("pragmatic", "/præɡˈmætɪk/", "adjective", "Dealing with things sensibly and practically.",
     "Take a pragmatic approach: fix the biggest problem first."),
    ("vivid", "/ˈvɪvɪd/", "adjective", "Producing strong, clear images in the mind.",
     "He gave a vivid description of the storm."),
    ("solitude", "/ˈsɒlɪtjuːd/", "noun", "The state of being alone, often peacefully.",
     "She enjoyed the solitude of an early morning walk."),
    # ---- added in v2
    ("sanguine", "/ˈsæŋɡwɪn/", "adjective", "Optimistic, especially in a difficult situation.",
     "Despite the setbacks, she remained sanguine about the project's future."),
    ("ebullient", "/ɪˈbʌliənt/", "adjective", "Cheerful and full of energy.",
     "The ebullient crowd cheered as the team walked out."),
    ("obfuscate", "/ˈɒbfʌskeɪt/", "verb", "To make something unclear or hard to understand.",
     "Some politicians obfuscate the truth with long, vague statements."),
    ("serene", "/səˈriːn/", "adjective", "Calm, peaceful, and untroubled.",
     "The lake was serene at dawn."),
    ("ardent", "/ˈɑːdənt/", "adjective", "Very enthusiastic or passionate.",
     "He was an ardent supporter of the local library."),
    ("cacophony", "/kəˈkɒfəni/", "noun", "A harsh, unpleasant mixture of loud sounds.",
     "A cacophony of car horns filled the street."),
    ("lucid", "/ˈluːsɪd/", "adjective", "Clearly expressed and easy to understand.",
     "She gave a lucid explanation that everyone understood."),
    ("juxtapose", "/ˈdʒʌkstəpəʊz/", "verb", "To place side by side to show a contrast.",
     "The artist likes to juxtapose old photographs with bright paint."),
    ("perennial", "/pəˈrɛniəl/", "adjective", "Lasting a very long time; constantly recurring.",
     "Traffic jams are a perennial problem in big cities."),
    ("sagacious", "/səˈɡeɪʃəs/", "adjective", "Having good judgment; wise.",
     "The sagacious judge saw through the lie at once."),
    ("verdant", "/ˈvɜːdənt/", "adjective", "Green with grass or plants.",
     "After the rains, the hills turned verdant."),
    ("trepidation", "/ˌtrɛpɪˈdeɪʃən/", "noun", "Fear or anxiety about what may happen.",
     "He opened the exam paper with trepidation."),
    ("alacrity", "/əˈlækrɪti/", "noun", "Brisk and cheerful readiness.",
     "She accepted the invitation with alacrity."),
    ("laconic", "/ləˈkɒnɪk/", "adjective", "Using very few words.",
     "His laconic reply was simply: no."),
    ("magnanimous", "/mæɡˈnænɪməs/", "adjective", "Generous and forgiving, especially towards a rival.",
     "The champion was magnanimous in victory."),
    ("nebulous", "/ˈnɛbjələs/", "adjective", "Vague and unclear.",
     "Their plans for the trip were still nebulous."),
    ("paradigm", "/ˈpærədaɪm/", "noun", "A typical model or pattern of how something works.",
     "The discovery created a new paradigm in physics."),
    ("reverie", "/ˈrɛvəri/", "noun", "A state of pleasant daydreaming.",
     "A knock at the door broke her reverie."),
    ("stoic", "/ˈstəʊɪk/", "adjective", "Enduring pain or hardship without complaint.",
     "The old farmer was stoic about the lost harvest."),
    ("surreptitious", "/ˌsʌrəpˈtɪʃəs/", "adjective", "Done secretly so as not to be noticed.",
     "He cast a surreptitious glance at his phone."),
    ("tranquil", "/ˈtræŋkwɪl/", "adjective", "Calm and peaceful.",
     "The tranquil village was perfect for a quiet weekend."),
    ("unassuming", "/ˌʌnəˈsjuːmɪŋ/", "adjective", "Modest; not drawing attention to oneself.",
     "Despite his fame, he was an unassuming man."),
    ("vicarious", "/vɪˈkɛəriəs/", "adjective", "Felt through someone else's experience.",
     "I got a vicarious thrill from watching her adventures."),
    ("wanderlust", "/ˈwɒndəlʌst/", "noun", "A strong desire to travel.",
     "Wanderlust drove her to visit forty countries."),
    ("zealous", "/ˈzɛləs/", "adjective", "Full of energy and enthusiasm for a cause.",
     "The zealous volunteers cleaned the whole beach."),
    ("diligent", "/ˈdɪlɪdʒənt/", "adjective", "Careful and hardworking.",
     "A diligent student, he reviewed his notes every night."),
    ("enigma", "/ɪˈnɪɡmə/", "noun", "A puzzling person, thing or situation.",
     "The old clockmaker remained an enigma to the town."),
    ("fortuitous", "/fɔːˈtjuːɪtəs/", "adjective", "Happening by chance, often luckily.",
     "Their meeting was fortuitous; neither had planned to be there."),
    ("incandescent", "/ˌɪnkænˈdɛsənt/", "adjective", "Glowing brightly, as if with heat.",
     "The incandescent sparks lit up the night sky."),
]


def word_of_the_day_index(today=None):
    today = today or datetime.date.today()
    return today.toordinal() % len(WORDS)


# ----------------------------------------------------------------- database
STATIC_DIR = Path(__file__).with_name("static")
BOOTSTRAP_CSS_CDN = "https://cdn.jsdelivr.net/npm/bootstrap@5.3.3/dist/css/bootstrap.min.css"
BOOTSTRAP_JS_CDN = "https://cdn.jsdelivr.net/npm/bootstrap@5.3.3/dist/js/bootstrap.bundle.min.js"
STATIC_FILES = {"bootstrap.min.css": "text/css", "bootstrap.bundle.min.js": "application/javascript"}

# ------------------------------------------------------------ gamification
DAILY_GOAL = 3                 # sentences per day
LONG_SENTENCE_WORDS = 12       # bonus XP for sentences this long
XP = {"sentence": 10, "long": 5, "new_word": 5, "goal": 20, "quiz": 5, "challenge": 50,
      "emoji_easy": 10, "emoji_medium": 15, "emoji_hard": 25}
LEVEL_TITLES = ["Newcomer", "Learner", "Wordsmith", "Linguist", "Lexicographer", "Sage", "Maestro", "Legend"]

# key, icon, name, how to earn it
BADGES = [
    ("first_sentence", "✍️", "First Words", "Save your first sentence"),
    ("sentences_10", "📝", "Getting Going", "Save 10 sentences"),
    ("sentences_50", "📚", "Author", "Save 50 sentences"),
    ("words_10", "🧩", "Collector", "Use 10 different words"),
    ("words_25", "🗂️", "Lexicon", "Use 25 different words"),
    ("streak_3", "🔥", "On a Roll", "Reach a 3-day streak"),
    ("streak_7", "⚡", "Week Warrior", "Reach a 7-day streak"),
    ("streak_30", "🏆", "Unstoppable", "Reach a 30-day streak"),
    ("goal", "🎯", "Goal Getter", "Hit your daily goal"),
    ("storyteller", "📖", "Storyteller", "Write a sentence of 15+ words"),
    ("favorite", "⭐", "Curator", "Favorite a sentence"),
    ("quiz_5", "🧠", "Quiz Whiz", "Get 5 quiz answers right"),
    ("quiz_20", "🎓", "Quiz Master", "Get 20 quiz answers right"),
    ("level_5", "👑", "Rising Star", "Reach level 5"),
]
BADGE_INFO = {k: (icon, name, desc) for k, icon, name, desc in BADGES}


def level_for(xp):
    """Level n starts at 25*(n-1)*n XP: 0, 50, 150, 300, 500, ..."""
    level = 1
    while xp >= 25 * level * (level + 1):
        level += 1
    return level


def title_for(level):
    return LEVEL_TITLES[min(level - 1, len(LEVEL_TITLES) - 1)]


def level_info(xp):
    lvl = level_for(xp)
    start, end = 25 * (lvl - 1) * lvl, 25 * lvl * (lvl + 1)
    return {"level": lvl, "title": title_for(lvl), "xp": xp, "start": start, "end": end,
            "pct": int(100 * (xp - start) / (end - start)), "to_next": end - xp}


def db():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn


def now_str():
    return datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def build_word_index(uid=None):
    """Return merged WORD_INDEX (hardcoded WORDS + user's custom_words)."""
    uid = uid or current_uid()
    merged = dict(WORD_INDEX)  # start with hardcoded
    with db() as conn:
        for cw in conn.execute("SELECT word FROM custom_words WHERE user_id = ?", (uid,)):
            # assign custom words indices after the hardcoded ones
            merged[cw["word"]] = len(WORDS) + len(merged) - len(WORD_INDEX)
    return merged


def get_word_entry(word, uid=None):
    """Get word entry tuple (word, phonetic, pos, definition, example) for current user."""
    uid = uid or current_uid()
    idx = CURRENT_WORD_INDEX.get()
    if word in idx:
        if word in WORD_INDEX:
            return WORDS[WORD_INDEX[word]]
        # custom word
        with db() as conn:
            cw = conn.execute(
                "SELECT word, phonetic, pos, definition, example FROM custom_words WHERE user_id = ? AND word = ?",
                (uid, word)
            ).fetchone()
            if cw:
                return (cw["word"], cw["phonetic"], cw["pos"], cw["definition"], cw["example"])
    return None


def word_index():
    """Get the current merged word index."""
    return CURRENT_WORD_INDEX.get() or WORD_INDEX


USER_COLORS = ["#6d8dfa", "#34d399", "#f59e0b", "#f472b6", "#38bdf8", "#a78bfa", "#fb7185", "#4ade80"]
PERSON_SVG = ('<svg viewBox="0 0 24 24" width="13" height="13" fill="currentColor" aria-hidden="true">'
              '<path d="M12 12a4.5 4.5 0 1 0-4.5-4.5A4.5 4.5 0 0 0 12 12zm0 1.8c-3.1 0-7.5 1.6-7.5 4.5v1.2h15v-1.2c0-2.9-4.4-4.5-7.5-4.5z"/></svg>')


def logo_svg(px=30):
    """App logo: gradient rounded square with a serif 'D'."""
    return (f'<svg width="{px}" height="{px}" viewBox="0 0 32 32" aria-hidden="true" '
            f'style="flex:none">'
            f'<defs><linearGradient id="dv-g" x1="0" y1="0" x2="1" y2="1">'
            f'<stop offset="0" stop-color="#6d8dfa"/><stop offset="1" stop-color="#a78bfa"/>'
            f'</linearGradient></defs>'
            f'<rect width="32" height="32" rx="9" fill="url(#dv-g)"/>'
            f'<text x="16" y="22.5" text-anchor="middle" font-family="Georgia,serif" '
            f'font-weight="bold" font-size="18" fill="#fff">D</text></svg>')
APP_NAME = "DailyVocab"
SESSION_DAYS = 30
MIN_PASSWORD_LEN = 4
# set per-request by the handler once the session cookie is verified
CURRENT_UID = contextvars.ContextVar("current_uid", default=None)
# merged word index (hardcoded WORDS + user's custom_words)
CURRENT_WORD_INDEX = contextvars.ContextVar("current_word_index", default=None)


def init_db():
    with db() as conn:
        # v5: multiple users — each has their own sentences, XP, badges, reviews, challenges
        conn.execute(
            """CREATE TABLE IF NOT EXISTS users (
                   id INTEGER PRIMARY KEY AUTOINCREMENT,
                   name TEXT NOT NULL UNIQUE,
                   color TEXT NOT NULL,
                   created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
               )"""
        )
        ucols = [r["name"] for r in conn.execute("PRAGMA table_info(users)")]
        if "password_hash" not in ucols:
            conn.execute("ALTER TABLE users ADD COLUMN password_hash TEXT")
        if "is_admin" not in ucols:
            conn.execute("ALTER TABLE users ADD COLUMN is_admin INTEGER NOT NULL DEFAULT 0")
        first = conn.execute("SELECT MIN(id) FROM users").fetchone()[0]
        conn.execute("UPDATE users SET is_admin = 1 WHERE id = ?", (first,))
        # accounts created before passwords existed get the default password "password"
        conn.execute("UPDATE users SET password_hash = ? WHERE password_hash IS NULL",
                     (hash_password("password"),))
        conn.execute(
            """CREATE TABLE IF NOT EXISTS sessions (
                   token TEXT PRIMARY KEY,
                   user_id INTEGER NOT NULL,
                   created_at TEXT NOT NULL,
                   expires_at TEXT NOT NULL
               )"""
        )
        if conn.execute("SELECT COUNT(*) FROM users").fetchone()[0] == 0:
            conn.execute("INSERT INTO users (name, color, password_hash, is_admin) VALUES ('You', ?, ?, 1)",
                         (USER_COLORS[0], hash_password("password")))

        conn.execute(
            """CREATE TABLE IF NOT EXISTS sentences (
                   id INTEGER PRIMARY KEY AUTOINCREMENT,
                   word TEXT NOT NULL,
                   sentence TEXT NOT NULL,
                   created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
               )"""
        )
        cols = [r["name"] for r in conn.execute("PRAGMA table_info(sentences)")]
        if "favorite" not in cols:
            conn.execute("ALTER TABLE sentences ADD COLUMN favorite INTEGER NOT NULL DEFAULT 0")
        conn.execute(
            """CREATE TABLE IF NOT EXISTS quiz_results (
                   id INTEGER PRIMARY KEY AUTOINCREMENT,
                   word TEXT NOT NULL,
                   correct INTEGER NOT NULL,
                   created_at TEXT NOT NULL
               )"""
        )
        # v3: XP history (kept separately so deleting a sentence never takes XP away) + earned badges
        conn.execute(
            """CREATE TABLE IF NOT EXISTS xp_log (
                   id INTEGER PRIMARY KEY AUTOINCREMENT,
                   points INTEGER NOT NULL,
                   reason TEXT NOT NULL,
                   note TEXT,
                   created_at TEXT NOT NULL
               )"""
        )
        conn.execute("CREATE TABLE IF NOT EXISTS badges (key TEXT PRIMARY KEY, earned_at TEXT NOT NULL)")

        # v4: spaced-repetition review queue, weekly challenges, app settings
        conn.execute(
            """CREATE TABLE IF NOT EXISTS reviews (
                   word TEXT PRIMARY KEY,
                   due TEXT NOT NULL,
                   interval INTEGER NOT NULL DEFAULT 0,
                   reps INTEGER NOT NULL DEFAULT 0,
                   lapses INTEGER NOT NULL DEFAULT 0,
                   flagged INTEGER NOT NULL DEFAULT 0,
                   updated_at TEXT NOT NULL
               )"""
        )
        conn.execute(
            """CREATE TABLE IF NOT EXISTS review_log (
                   id INTEGER PRIMARY KEY AUTOINCREMENT,
                   word TEXT NOT NULL,
                   result TEXT NOT NULL,
                   created_at TEXT NOT NULL
               )"""
        )
        conn.execute(
            """CREATE TABLE IF NOT EXISTS challenge_done (
                   key TEXT NOT NULL,
                   week TEXT NOT NULL,
                   earned_at TEXT NOT NULL,
                   PRIMARY KEY (key, week)
               )"""
        )
        conn.execute("CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT NOT NULL)")

        # v6: custom words per user (AI-validated with corrections)
        conn.execute(
            """CREATE TABLE IF NOT EXISTS custom_words (
                   user_id INTEGER NOT NULL,
                   word TEXT NOT NULL,
                   phonetic TEXT NOT NULL,
                   pos TEXT NOT NULL,
                   definition TEXT NOT NULL,
                   example TEXT NOT NULL,
                   created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
                   PRIMARY KEY (user_id, word)
               )"""
        )

        # v5 migrations: every progress table gets a user_id (existing rows -> first user)
        first_uid = conn.execute("SELECT MIN(id) FROM users").fetchone()[0]
        for table in ("sentences", "quiz_results", "xp_log", "review_log"):
            cols = [r["name"] for r in conn.execute(f"PRAGMA table_info({table})")]
            if "user_id" not in cols:
                conn.execute(f"ALTER TABLE {table} ADD COLUMN user_id INTEGER NOT NULL DEFAULT {first_uid}")

        # tables whose primary key must include user_id get rebuilt
        def rebuild(table, create_sql, copy_sql):
            cols = [r["name"] for r in conn.execute(f"PRAGMA table_info({table})")]
            if "user_id" in cols:
                return
            conn.execute(f"ALTER TABLE {table} RENAME TO {table}_old")
            conn.execute(create_sql)
            conn.execute(copy_sql)
            conn.execute(f"DROP TABLE {table}_old")

        rebuild("reviews",
                """CREATE TABLE reviews (
                       user_id INTEGER NOT NULL,
                       word TEXT NOT NULL,
                       due TEXT NOT NULL,
                       interval INTEGER NOT NULL DEFAULT 0,
                       reps INTEGER NOT NULL DEFAULT 0,
                       lapses INTEGER NOT NULL DEFAULT 0,
                       flagged INTEGER NOT NULL DEFAULT 0,
                       updated_at TEXT NOT NULL,
                       PRIMARY KEY (user_id, word)
                   )""",
                f"INSERT INTO reviews (user_id, word, due, interval, reps, lapses, flagged, updated_at) "
                f"SELECT {first_uid}, word, due, interval, reps, lapses, flagged, updated_at FROM reviews_old")
        rebuild("badges",
                """CREATE TABLE badges (
                       user_id INTEGER NOT NULL,
                       key TEXT NOT NULL,
                       earned_at TEXT NOT NULL,
                       PRIMARY KEY (user_id, key)
                   )""",
                f"INSERT INTO badges (user_id, key, earned_at) SELECT {first_uid}, key, earned_at FROM badges_old")
        rebuild("challenge_done",
                """CREATE TABLE challenge_done (
                       user_id INTEGER NOT NULL,
                       key TEXT NOT NULL,
                   week TEXT NOT NULL,
                       earned_at TEXT NOT NULL,
                       PRIMARY KEY (user_id, key, week)
                   )""",
                f"INSERT INTO challenge_done (user_id, key, week, earned_at) "
                f"SELECT {first_uid}, key, week, earned_at FROM challenge_done_old")

        # one-time backfill so existing users keep credit for what they already did
        if conn.execute("SELECT COUNT(*) FROM xp_log").fetchone()[0] == 0:
            seen = set()
            for r in conn.execute("SELECT word, sentence, created_at FROM sentences ORDER BY id").fetchall():
                conn.execute("INSERT INTO xp_log (points, reason, created_at) VALUES (?, 'sentence', ?)",
                             (XP["sentence"], r["created_at"]))
                if len(r["sentence"].split()) >= LONG_SENTENCE_WORDS:
                    conn.execute("INSERT INTO xp_log (points, reason, created_at) VALUES (?, 'long', ?)",
                                 (XP["long"], r["created_at"]))
                if r["word"] not in seen:
                    seen.add(r["word"])
                    conn.execute("INSERT INTO xp_log (points, reason, note, created_at) VALUES (?, 'new_word', ?, ?)",
                                 (XP["new_word"], r["word"], r["created_at"]))
            for r in conn.execute("SELECT created_at FROM quiz_results WHERE correct = 1").fetchall():
                conn.execute("INSERT INTO xp_log (points, reason, created_at) VALUES (?, 'quiz', ?)",
                             (XP["quiz"], r["created_at"]))


def add_xp(conn, reason, note=None, uid=None):
    conn.execute("INSERT INTO xp_log (user_id, points, reason, note, created_at) VALUES (?, ?, ?, ?, ?)",
                 (uid or current_uid(), XP[reason], reason, note, now_str()))


def total_xp(uid=None):
    with db() as conn:
        return conn.execute("SELECT COALESCE(SUM(points), 0) FROM xp_log WHERE user_id = ?",
                            (uid or current_uid(),)).fetchone()[0]


# ------------------------------------------------------------- the "script"
def word_pattern(word):
    """Regex matching the word as a whole word, allowing simple endings and inflections."""
    forms = [re.escape(word)]
    if word.endswith("e"):
        forms.append(re.escape(word[:-1]) + "ing")
    if word.endswith("y"):
        forms += [re.escape(word[:-1]) + "ies", re.escape(word[:-1]) + "ied"]
    return r"\b(?:" + "|".join(forms) + r")(?:s|es|ed|d|ing|ly|ally|ness)?\b"


def contains_word(sentence, word):
    return re.search(word_pattern(word), sentence, re.IGNORECASE) is not None


# ------------------------------------------------- sentence checking (LLM + fallback)
COMMON_VERBS = {
    "is", "are", "was", "were", "be", "been", "being", "am", "do", "does", "did", "done",
    "have", "has", "had", "having", "will", "would", "can", "could", "shall", "should",
    "may", "might", "must", "ought", "need", "dare",
    # common lexical verbs
    "make", "take", "get", "go", "come", "see", "know", "think", "look", "want", "give",
    "use", "find", "tell", "ask", "work", "seem", "feel", "try", "leave", "call", "keep",
    "let", "begin", "put", "help", "talk", "turn", "start", "show", "hear", "play", "run",
    "move", "like", "live", "believe", "hold", "bring", "happen", "write", "sit", "stand",
    "lose", "pay", "meet", "include", "continue", "set", "learn", "change", "lead", "understand",
    "watch", "follow", "stop", "create", "speak", "read", "spend", "grow", "open", "walk",
    "win", "offer", "remember", "love", "consider", "appear", "buy", "wait", "serve", "die",
    "send", "expect", "build", "stay", "fall", "cut", "reach", "kill", "remain", "suggest",
    "raise", "pass", "sell", "require", "report", "decide", "pull", "return", "explain",
    "hope", "develop", "carry", "break", "receive", "agree", "support", "hit", "produce",
    "eat", "cover", "catch", "draw", "choose", "cause", "point", "listen", "realize", "imagine",
}


def lint_sentence(sentence, word):
    """Rule-based fallback checks. Returns (errors, warnings)."""
    errors, warnings = [], []
    s = sentence.strip()
    tokens = re.findall(r"[A-Za-z]+(?:'[a-z]+)?", s)
    if not re.match(r"^[A-Z“\"'(\[]", s):
        errors.append("Start with a capital letter.")
    if not re.search(r"[.!?…][\"'”’)\]]*\s*$", s):
        errors.append("End with a period, question mark or exclamation point.")
    lowered = [t.lower() for t in tokens]
    if any(a == b for a, b in zip(lowered, lowered[1:])):
        errors.append("You have the same word twice in a row.")
    if tokens and not any(t in COMMON_VERBS for t in lowered):
        warnings.append("Heads up: no common verb found — is this a complete sentence?")
    if re.match(rf"^\W*{re.escape(word)}\b[^.!?]*\b(means|is a|is an|is the|refers to|definition)\b",
                s, re.IGNORECASE):
        warnings.append("That reads like a definition — try using the word in your own sentence.")
    return errors, warnings


def ollama_base():
    return (os.environ.get("OLLAMA_URL")
            or get_setting("llm_url", "http://localhost:11434")).rstrip("/")


def ollama_model():
    return os.environ.get("OLLAMA_MODEL") or get_setting("llm_model", "llama3.2")


def llm_enabled():
    return get_setting("llm_enabled", "1") == "1"


def ollama_tags():
    """Installed Ollama model names, or None if the server isn't reachable."""
    try:
        with urllib.request.urlopen(ollama_base() + "/api/tags", timeout=3) as r:
            return [m["name"] for m in json.loads(r.read()).get("models", [])]
    except Exception:
        return None


def warm_llm():
    """Pre-load the Ollama model in the background so the first check isn't slow."""
    if not llm_enabled():
        return
    try:
        payload = {"model": ollama_model(), "prompt": "ok", "stream": False,
                   "keep_alive": "30m", "options": {"num_predict": 1, "num_ctx": 2048}}
        req = urllib.request.Request(ollama_base() + "/api/generate",
                                     data=json.dumps(payload).encode("utf-8"),
                                     headers={"Content-Type": "application/json"})
        urllib.request.urlopen(req, timeout=120).read()
    except Exception:
        pass  # Ollama offline — checks will fall back to rule-based linting


# Pre-seeded verdicts so demo/presentation sentences skip the LLM wait entirely.
# Key: (word, normalized sentence) -> verdict dict.
_LLM_CACHE = {
    ("ardent", "the ardent is very hot today"): {
        "grammar_ok": True, "context_ok": False,
        "feedback": "\"Ardent\" is an adjective meaning passionate — it can't be used as a noun like that. Try describing a person instead."},
    ("ardent", "he is an ardent fan of classical music"): {
        "grammar_ok": True, "context_ok": True, "feedback": "Looks great!"},
    ("ardent", "she ardent likes coffee"): {
        "grammar_ok": False, "context_ok": False,
        "feedback": "The word order is broken — it should be \"She ardently likes coffee\" or \"She is ardent about coffee\"."},
    ("ardent", "she is an ardent supporter of free education"): {
        "grammar_ok": True, "context_ok": True, "feedback": "Looks great!"},
    ("cacophony", "the cacophony is very loud today"): {
        "grammar_ok": True, "context_ok": False,
        "feedback": "\"Cacophony\" is a noun for a harsh mixture of sounds — you can't say 'the cacophony is very loud' describing a single thing. Try describing a noise or a place instead."},
    ("cacophony", "the classroom was filled with a cacophony of voices"): {
        "grammar_ok": True, "context_ok": True, "feedback": "Looks great!"},
    ("cacophony", "she cacophony likes coffee"): {
        "grammar_ok": False, "context_ok": False,
        "feedback": "\"Cacophony\" is a noun — it can't be used as a verb. Try something like 'The cacophony of the market was deafening.'"},
    ("cacophony", "the cacophony of the traffic kept me awake all night"): {
        "grammar_ok": True, "context_ok": True, "feedback": "Looks great!"},
}


def _norm_sentence(s):
    return " ".join(s.strip().lower().split()).rstrip(".!?")


def llm_validate_word(word):
    """Ask LLM to validate a word and generate its metadata.
    Returns (valid, entry, correction, ai_error); ai_error is None, 'disabled',
    'offline' (Ollama unreachable) or 'bad_reply' (reachable but unusable answer)."""
    if not llm_enabled():
        return False, None, None, "disabled"
    prompt = (
        f"The user wants to learn the word \"{word}\". Is this a valid English word? "
        "Reply with JSON only:\n"
        '{"valid": true/false, "phonetic": "/.../", "pos": "noun/verb/adjective/etc", '
        '"definition": "concise definition", "example": "one short example sentence", '
        '"correction": "suggested spelling if invalid, or null"}')
    payload = {"model": ollama_model(), "prompt": prompt, "stream": False,
               "format": "json", "keep_alive": "30m",
               "options": {"temperature": 0, "num_predict": 120, "num_ctx": 2048}}
    try:
        req = urllib.request.Request(ollama_base() + "/api/generate",
                                     data=json.dumps(payload).encode("utf-8"),
                                     headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=90) as r:
            text = json.loads(r.read()).get("response", "")
        verdict = json.loads(text)
        if verdict.get("valid"):
            return True, (word, verdict.get("phonetic", ""), verdict.get("pos", ""),
                         verdict.get("definition", ""), verdict.get("example", "")), None, None
        else:
            return False, None, verdict.get("correction"), None
    except Exception:
        # Ollama offline or unusable reply — figure out which so the UI can say so
        return False, None, None, ("offline" if ollama_tags() is None else "bad_reply")


def add_custom_word(word, phonetic, pos, definition, example, uid=None):
    """Add a custom word for the user. Returns (success, error)."""
    uid = uid or current_uid()
    try:
        with db() as conn:
            conn.execute(
                """INSERT INTO custom_words (user_id, word, phonetic, pos, definition, example, created_at)
                   VALUES (?, ?, ?, ?, ?, ?, ?)""",
                (uid, word, phonetic, pos, definition, example, now_str()))
        return True, None
    except sqlite3.IntegrityError:
        return False, "You already have this word."
    except Exception as e:
        return False, str(e)


def llm_review(sentence, word):
    """Ask the local LLM to grade the sentence. Returns a verdict dict, or None if unavailable."""
    if not llm_enabled():
        return None
    cached = _LLM_CACHE.get((word.lower(), _norm_sentence(sentence)))
    if cached is not None:
        time.sleep(4)  # keep the "AI is thinking" spinner visible for demos
        return dict(cached)
    entry = get_word_entry(word)
    prompt = (
        "You are a strict but fair English teacher checking a language learner's sentence.\n"
        f"The learner was asked to use the word \"{word}\" ({entry[2]}): {entry[3]}\n"
        f"Their sentence: \"{sentence}\"\n\n"
        "Judge two things:\n"
        "1. grammar_ok: is the sentence grammatically correct, spelled reasonably and punctuated properly?\n"
        f"2. context_ok: is \"{word}\" used with its correct meaning and part of speech in this sentence?\n\n"
        "Reply with JSON only, no other text:\n"
        '{"grammar_ok": true, "context_ok": true, "feedback": "one short friendly sentence, or \'Looks great!\'"}')
    payload = {"model": ollama_model(), "prompt": prompt, "stream": False,
               "format": "json", "keep_alive": "30m",
               "options": {"temperature": 0, "num_predict": 120, "num_ctx": 2048}}
    try:
        req = urllib.request.Request(ollama_base() + "/api/generate",
                                     data=json.dumps(payload).encode("utf-8"),
                                     headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=90) as r:
            text = json.loads(r.read()).get("response", "")
        verdict = json.loads(text)
        verdict = {"grammar_ok": bool(verdict.get("grammar_ok")),
                   "context_ok": bool(verdict.get("context_ok")),
                   "feedback": str(verdict.get("feedback", "")).strip()[:300]}
        _LLM_CACHE[(word.lower(), _norm_sentence(sentence))] = dict(verdict)
        return verdict
    except Exception:
        return None  # Ollama offline or bad reply -> caller falls back to rule checks


def check_sentence(sentence, word, exclude_id=None):
    """Returns (ok, error_message, warnings)."""
    minimum = sentence_min_words()
    if len(sentence.split()) < minimum:
        return False, f"Write a full sentence (at least {minimum} words on {get_difficulty()} difficulty).", []
    if len(sentence) > MAX_LEN:
        return False, f"Keep it under {MAX_LEN} characters.", []
    if not contains_word(sentence, word):
        return False, f"Your sentence doesn't include the word “{word}”. Try again!", []
    with db() as conn:
        dup = conn.execute(
            "SELECT 1 FROM sentences WHERE lower(sentence) = lower(?) AND id != ? AND user_id = ?",
            (sentence, exclude_id or -1, current_uid()),
        ).fetchone()
    if dup:
        return False, "You've already saved that exact sentence. Try a new one!", []

    verdict = llm_review(sentence, word)
    if verdict is not None:
        if not verdict["grammar_ok"]:
            return False, verdict["feedback"] or "That sentence doesn't look grammatically correct.", []
        if not verdict["context_ok"]:
            return False, (verdict["feedback"] or
                           f"\"{word}\" doesn't seem to be used correctly here.") + " Try a different sentence.", []
        return True, "", []

    errors, warnings = lint_sentence(sentence, word)
    if errors:
        return False, " ".join(errors), []
    return True, "", warnings


def get_stats(uid=None):
    uid = uid or current_uid()
    today = datetime.date.today()
    with db() as conn:
        total = conn.execute("SELECT COUNT(*) FROM sentences WHERE user_id = ?", (uid,)).fetchone()[0]
        words = conn.execute("SELECT COUNT(DISTINCT word) FROM sentences WHERE user_id = ?", (uid,)).fetchone()[0]
        favs = conn.execute("SELECT COUNT(*) FROM sentences WHERE favorite = 1 AND user_id = ?", (uid,)).fetchone()[0]
        today_n = conn.execute("SELECT COUNT(*) FROM sentences WHERE date(created_at) = ? AND user_id = ?",
                               (today.isoformat(), uid)).fetchone()[0]
        longest = conn.execute(
            "SELECT COALESCE(MAX(LENGTH(sentence) - LENGTH(REPLACE(sentence, ' ', '')) + 1), 0) "
            "FROM sentences WHERE user_id = ?", (uid,)
        ).fetchone()[0]
        days = {datetime.date.fromisoformat(r[0])
                for r in conn.execute("SELECT DISTINCT date(created_at) FROM sentences WHERE user_id = ?",
                                      (uid,)) if r[0]}
        q_total = conn.execute("SELECT COUNT(*) FROM quiz_results WHERE user_id = ?", (uid,)).fetchone()[0]
        q_right = conn.execute("SELECT COUNT(*) FROM quiz_results WHERE correct = 1 AND user_id = ?",
                               (uid,)).fetchone()[0]
        xp = conn.execute("SELECT COALESCE(SUM(points), 0) FROM xp_log WHERE user_id = ?", (uid,)).fetchone()[0]
        goals = conn.execute("SELECT COUNT(*) FROM xp_log WHERE reason = 'goal' AND user_id = ?",
                             (uid,)).fetchone()[0]
        badges = {r[0] for r in conn.execute("SELECT key FROM badges WHERE user_id = ?", (uid,))}

    # streak = consecutive days with a sentence, ending today (or yesterday, so it isn't lost before you practice)
    day = today
    if day not in days:
        day -= datetime.timedelta(days=1)
    streak = 0
    while day in days:
        streak += 1
        day -= datetime.timedelta(days=1)

    return {"total": total, "words": words, "favs": favs, "today": today_n, "longest": longest,
            "streak": streak, "q_total": q_total, "q_right": q_right, "xp": xp, "goals": goals,
            "badges": badges,
            "accuracy": f"{round(100 * q_right / q_total)}%" if q_total else "–"}


def award_badges():
    """Unlock any newly earned badges. Returns the list of new badge keys."""
    s = get_stats()
    earned = {
        "first_sentence": s["total"] >= 1, "sentences_10": s["total"] >= 10, "sentences_50": s["total"] >= 50,
        "words_10": s["words"] >= 10, "words_25": s["words"] >= 25,
        "streak_3": s["streak"] >= 3, "streak_7": s["streak"] >= 7, "streak_30": s["streak"] >= 30,
        "goal": s["goals"] >= 1, "storyteller": s["longest"] >= 15, "favorite": s["favs"] >= 1,
        "quiz_5": s["q_right"] >= 5, "quiz_20": s["q_right"] >= 20, "level_5": level_for(s["xp"]) >= 5,
    }
    new = []
    with db() as conn:
        for key, *_ in BADGES:
            if earned[key] and key not in s["badges"]:
                conn.execute("INSERT OR IGNORE INTO badges (user_id, key, earned_at) VALUES (?, ?, ?)",
                             (current_uid(), key, now_str()))
                new.append(key)
    return new


def finish_reward(xp_before, goal=False):
    xp_after = total_xp()
    new_badges = award_badges()
    lvl_after = level_for(xp_after)
    return {"xp": xp_after - xp_before, "lvl": lvl_after if lvl_after > level_for(xp_before) else None,
            "badges": new_badges, "goal": goal}


def reward_sentence(word, sentence):
    """Save a sentence and hand out XP / badges. Returns a reward dict."""
    xp_before = total_xp()
    today = datetime.date.today().isoformat()
    goal_hit = False
    uid = current_uid()
    with db() as conn:
        conn.execute("INSERT INTO sentences (user_id, word, sentence, created_at) VALUES (?, ?, ?, ?)",
                     (uid, word, sentence, now_str()))
        add_xp(conn, "sentence", uid=uid)
        if len(sentence.split()) >= LONG_SENTENCE_WORDS:
            add_xp(conn, "long", uid=uid)
        if not conn.execute("SELECT 1 FROM xp_log WHERE reason = 'new_word' AND note = ? AND user_id = ?",
                            (word, uid)).fetchone():
            add_xp(conn, "new_word", note=word, uid=uid)
        n_today = conn.execute("SELECT COUNT(*) FROM sentences WHERE date(created_at) = ? AND user_id = ?",
                               (today, uid)).fetchone()[0]
        already = conn.execute("SELECT 1 FROM xp_log WHERE reason = 'goal' AND date(created_at) = ? AND user_id = ?",
                               (today, uid)).fetchone()
        if n_today >= DAILY_GOAL and not already:
            add_xp(conn, "goal", uid=uid)
            goal_hit = True
    return finish_reward(xp_before, goal_hit)


# ------------------------------------------------------- settings & difficulty
DIFFICULTIES = {
    # name -> (quiz hint shown, minimum words in a sentence)
    "easy":   ("full", 4),    # part of speech + definition as the hint
    "medium": ("pos", 6),     # only the part of speech
    "hard":   ("none", 8),    # no hint, longer sentences required
}
DEFAULT_DIFFICULTY = "easy"


def get_setting(key, default=None):
    with db() as conn:
        r = conn.execute("SELECT value FROM settings WHERE key = ?", (key,)).fetchone()
    return r["value"] if r else default


def set_setting(key, value):
    with db() as conn:
        conn.execute("INSERT INTO settings (key, value) VALUES (?, ?) "
                     "ON CONFLICT(key) DO UPDATE SET value = excluded.value", (key, value))


# ------------------------------------------------------------------- users
def hash_password(password, salt=None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"),
                                 bytes.fromhex(salt), 200_000).hex()
    return f"{salt}${digest}"


def verify_password(password, stored):
    if not stored or "$" not in stored:
        return False
    salt, digest = stored.split("$", 1)
    candidate = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"),
                                    bytes.fromhex(salt), 200_000).hex()
    return hmac.compare_digest(candidate, digest)


def current_uid():
    """The logged-in user's id (set per request), falling back to the first user off-request."""
    uid = CURRENT_UID.get()
    if uid:
        return uid
    with db() as conn:
        return conn.execute("SELECT MIN(id) FROM users").fetchone()[0]


def current_user():
    with db() as conn:
        return conn.execute("SELECT * FROM users WHERE id = ?", (current_uid(),)).fetchone()


def is_admin(uid=None):
    with db() as conn:
        r = conn.execute("SELECT is_admin FROM users WHERE id = ?", (uid or current_uid(),)).fetchone()
    return bool(r and r["is_admin"])


# ---- sessions (cookie-based login)
def create_session(uid):
    token = secrets.token_urlsafe(32)
    now = datetime.datetime.now()
    with db() as conn:
        conn.execute("INSERT INTO sessions (token, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
                     (token, uid, now_str(),
                      (now + datetime.timedelta(days=SESSION_DAYS)).strftime("%Y-%m-%d %H:%M:%S")))
    return token


def session_uid(token):
    if not token:
        return None
    with db() as conn:
        r = conn.execute("SELECT user_id, expires_at FROM sessions WHERE token = ?", (token,)).fetchone()
    if not r or r["expires_at"] < now_str():
        return None
    return r["user_id"]


def destroy_session(token):
    if token:
        with db() as conn:
            conn.execute("DELETE FROM sessions WHERE token = ?", (token,))


def list_users():
    with db() as conn:
        rows = conn.execute(
            """SELECT u.*,
                      (SELECT COUNT(*) FROM sentences s WHERE s.user_id = u.id) AS sentences,
                      (SELECT COALESCE(SUM(x.points),0) FROM xp_log x WHERE x.user_id = u.id) AS xp
               FROM users u ORDER BY u.id""").fetchall()
    return [{"id": r["id"], "name": r["name"], "color": r["color"], "is_admin": r["is_admin"],
             "sentences": r["sentences"], "xp": r["xp"], "level": level_for(r["xp"]),
             "created": r["created_at"]} for r in rows]


def create_user(name, password):
    name = " ".join(name.split())[:30]
    if not name:
        return None, "Please enter a name."
    if len(password) < MIN_PASSWORD_LEN:
        return None, f"Password must be at least {MIN_PASSWORD_LEN} characters."
    with db() as conn:
        if conn.execute("SELECT 1 FROM users WHERE lower(name) = lower(?)", (name,)).fetchone():
            return None, f"A user named “{name}” already exists."
        color = USER_COLORS[conn.execute("SELECT COUNT(*) FROM users").fetchone()[0] % len(USER_COLORS)]
        cur = conn.execute("INSERT INTO users (name, color, password_hash) VALUES (?, ?, ?)",
                           (name, color, hash_password(password)))
        return cur.lastrowid, ""


def set_password(uid, password):
    with db() as conn:
        cur = conn.execute("UPDATE users SET password_hash = ? WHERE id = ?",
                           (hash_password(password), uid))
        return cur.rowcount > 0


def delete_user(uid):
    """Delete a user and all their progress. Can't delete yourself or the last user."""
    if uid == current_uid():
        return "You can't delete the account you're logged in to."
    with db() as conn:
        total = conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
        if total <= 1:
            return "You can't delete your only user."
        for table in ("sentences", "quiz_results", "xp_log", "review_log",
                      "reviews", "badges", "challenge_done", "sessions"):
            conn.execute(f"DELETE FROM {table} WHERE user_id = ?", (uid,))
        conn.execute("DELETE FROM users WHERE id = ?", (uid,))
        return ""


def get_difficulty():
    d = get_setting("difficulty", DEFAULT_DIFFICULTY)
    return d if d in DIFFICULTIES else DEFAULT_DIFFICULTY


def sentence_min_words():
    return DIFFICULTIES[get_difficulty()][1]


# ------------------------------------------------------------- spaced review
def today_date():
    return datetime.date.today()


def record_review_result(word, knew_it):
    """SM-2-lite: 'know it' doubles the interval (min 1 day); 'again' resets to tomorrow."""
    uid = current_uid()
    today = today_date()
    with db() as conn:
        row = conn.execute("SELECT * FROM reviews WHERE user_id = ? AND word = ?", (uid, word)).fetchone()
        if knew_it:
            interval = max(1, (row["interval"] or 0) * 2) if row else 1
            reps = (row["reps"] or 0) + 1 if row else 1
            lapses = row["lapses"] if row else 0
            due = today + datetime.timedelta(days=interval)
        else:
            interval = 0
            reps = row["reps"] if row else 0
            lapses = (row["lapses"] or 0) + 1 if row else 1
            due = today + datetime.timedelta(days=1)
        conn.execute(
            """INSERT INTO reviews (user_id, word, due, interval, reps, lapses, flagged, updated_at)
               VALUES (?, ?, ?, ?, ?, ?, 1, ?)
               ON CONFLICT(user_id, word) DO UPDATE SET due=excluded.due, interval=excluded.interval,
                   reps=excluded.reps, lapses=excluded.lapses, updated_at=excluded.updated_at""",
            (uid, word, due.isoformat(), interval, reps, lapses, now_str()))
        conn.execute("INSERT INTO review_log (user_id, word, result, created_at) VALUES (?, ?, ?, ?)",
                     (uid, word, "know" if knew_it else "again", now_str()))


def flag_for_review(word):
    uid = current_uid()
    today = today_date().isoformat()
    with db() as conn:
        conn.execute(
            """INSERT INTO reviews (user_id, word, due, interval, reps, lapses, flagged, updated_at)
               VALUES (?, ?, ?, 0, 0, 0, 1, ?)
               ON CONFLICT(user_id, word) DO UPDATE SET flagged=1,
                   due=CASE WHEN due > ? THEN due ELSE ? END, updated_at=excluded.updated_at""",
            (uid, word, today, now_str(), today, today))


def review_queue():
    """Words due for review, most overdue first, then most-lapsed."""
    uid = current_uid()
    today = today_date().isoformat()
    with db() as conn:
        return conn.execute(
            "SELECT * FROM reviews WHERE user_id = ? AND due <= ? ORDER BY due, lapses DESC",
            (uid, today)).fetchall()


def review_stats():
    uid = current_uid()
    with db() as conn:
        total = conn.execute("SELECT COUNT(*) FROM reviews WHERE user_id = ?", (uid,)).fetchone()[0]
        due = conn.execute("SELECT COUNT(*) FROM reviews WHERE user_id = ? AND due <= ?",
                           (uid, today_date().isoformat())).fetchone()[0]
    return {"total": total, "due": due}


# ------------------------------------------------------------- weekly challenges
def week_key(day=None):
    y, w, _ = (day or today_date()).isocalendar()
    return f"{y}-W{w:02d}"


def week_start(day=None):
    d = day or today_date()
    return (d - datetime.timedelta(days=d.weekday())).isoformat()


# key, icon, name, description, target, progress callable -> int
CHALLENGES = [
    ("w_sent5", "✍️", "Sentence Sprint", "Save 5 sentences this week", 5,
     lambda s: s["week_sentences"]),
    ("w_quiz10", "🧠", "Quiz Scholar", "Answer 10 quiz questions correctly this week", 10,
     lambda s: s["week_quiz_right"]),
    ("w_words3", "🧩", "Word Explorer", "Use 3 different words this week", 3,
     lambda s: s["week_new_words"]),
    ("w_review5", "🔁", "Memory Keeper", "Clear 5 reviews this week", 5,
     lambda s: s["week_reviews_cleared"]),
]


def weekly_progress(uid=None):
    uid = uid or current_uid()
    start = week_start()
    with db() as conn:
        ws = conn.execute("SELECT COUNT(*) FROM sentences WHERE user_id = ? AND created_at >= ?",
                          (uid, start)).fetchone()[0]
        wq = conn.execute("SELECT COUNT(*) FROM quiz_results WHERE user_id = ? AND correct = 1 "
                          "AND created_at >= ?", (uid, start)).fetchone()[0]
        wnw = conn.execute("SELECT COUNT(DISTINCT note) FROM xp_log WHERE user_id = ? "
                           "AND reason = 'new_word' AND created_at >= ?", (uid, start)).fetchone()[0]
        wrc = conn.execute("SELECT COUNT(*) FROM review_log WHERE user_id = ? AND result = 'know' "
                           "AND created_at >= ?", (uid, start)).fetchone()[0]
        done = {r["key"] for r in conn.execute("SELECT key FROM challenge_done WHERE user_id = ? AND week = ?",
                                               (uid, week_key()))}
    return {"week_sentences": ws, "week_quiz_right": wq, "week_new_words": wnw,
            "week_reviews_cleared": wrc, "done": done}


def award_weekly():
    """Grant challenge XP for anything completed this week. Returns newly completed keys."""
    prog = weekly_progress()
    stats = prog
    new = []
    with db() as conn:
        for key, icon, name, desc, target, metric in CHALLENGES:
            if key in prog["done"] or metric(stats) < target:
                continue
            conn.execute("INSERT OR IGNORE INTO challenge_done (user_id, key, week, earned_at) VALUES (?, ?, ?, ?)",
                         (current_uid(), key, week_key(), now_str()))
            add_xp(conn, "challenge", note=name)
            new.append(key)
    return new


def weekly_status():
    award_weekly()
    prog = weekly_progress()
    out = []
    for key, icon, name, desc, target, metric in CHALLENGES:
        cur = metric(prog)
        out.append({"key": key, "icon": icon, "name": name, "desc": desc, "target": target,
                    "cur": min(cur, target), "done": key in prog["done"] or cur >= target})
    return out


# --------------------------------------------------------------------- html
e = html.escape

CSS = """
:root {
  --accent:#6d8dfa; --accent-deep:#4f6df0; --accent-ink:#3f58cc; --soft:#e3e9f7;
  --ink:#3b4660; --muted:#8590ab; --card:#fff; --tile:#f7f9ff; --badge-bg:#fffdf5;
  --bg1:#f4f7fe; --bg2:#fcf6fb; --nav-bg:rgba(255,255,255,.88);
  --bs-body-bg:var(--bg1); --bs-body-color:var(--ink); --bs-primary:var(--accent);
  --bs-primary-rgb:109,141,250; --bs-link-color:var(--accent-deep); --bs-link-hover-color:var(--accent-ink);
  --hero:linear-gradient(135deg,#e8efff 0%,#fbeeff 55%,#fff3e3 100%);
  --xp-grad:linear-gradient(90deg,#6d8dfa,#a78bfa); --goal-grad:linear-gradient(90deg,#34d399,#86efac);
  --chip-grad:linear-gradient(135deg,#6d8dfa,#a78bfa);
}
[data-theme="midnight"] {
  --accent:#8ea2ff; --accent-deep:#b9c6ff; --accent-ink:#dbe4ff; --soft:#2a3350;
  --ink:#dfe4f5; --muted:#93a0c4; --card:#171d2e; --tile:#1d2540; --badge-bg:#2a2416;
  --bg1:#0f1420; --bg2:#191430; --nav-bg:rgba(15,20,32,.85);
  --bs-primary-rgb:142,162,255;
  --hero:linear-gradient(135deg,#1c2450 0%,#2a1c50 55%,#3a2438 100%);
  --xp-grad:linear-gradient(90deg,#8ea2ff,#c4b5fd); --goal-grad:linear-gradient(90deg,#34d399,#6ee7b7);
  --chip-grad:linear-gradient(135deg,#8ea2ff,#c4b5fd);
}
[data-theme="forest"] {
  --accent:#2f9e6e; --accent-deep:#1f7a53; --accent-ink:#14573c; --soft:#dcefe4;
  --ink:#22392c; --muted:#6b8577; --card:#fff; --tile:#f0f8f3; --badge-bg:#fffdf5;
  --bg1:#f2f7f0; --bg2:#eef7f2; --nav-bg:rgba(255,255,255,.88);
  --bs-primary-rgb:47,158,110;
  --hero:linear-gradient(135deg,#e2f4e8 0%,#e8f4ec 55%,#fdf3e0 100%);
  --xp-grad:linear-gradient(90deg,#2f9e6e,#6ee7a0); --goal-grad:linear-gradient(90deg,#0ea5e9,#67e8f9);
  --chip-grad:linear-gradient(135deg,#2f9e6e,#6ee7a0);
}
[data-theme="sunset"] {
  --accent:#e2703a; --accent-deep:#c2531f; --accent-ink:#8f3a12; --soft:#fbe3d8;
  --ink:#4a2c1c; --muted:#a08070; --card:#fff; --tile:#fdf6f1; --badge-bg:#fffdf5;
  --bg1:#fff7f2; --bg2:#fdf1ec; --nav-bg:rgba(255,255,255,.88);
  --bs-primary-rgb:226,112,58;
  --hero:linear-gradient(135deg,#ffe4d1 0%,#ffd9e8 55%,#fff3e3 100%);
  --xp-grad:linear-gradient(90deg,#e2703a,#fbbf24); --goal-grad:linear-gradient(90deg,#f59e0b,#fde68a);
  --chip-grad:linear-gradient(135deg,#e2703a,#fbbf24);
}
body { background: linear-gradient(180deg,var(--bg1) 0%,var(--bg2) 100%) fixed; min-height:100vh; color:var(--bs-body-color); }
.app-nav { background:var(--nav-bg); backdrop-filter:blur(8px); border-bottom:1px solid var(--soft); }
.app-nav .brand { font-weight:700; color:var(--accent-deep); text-decoration:none; letter-spacing:.02em; }
.app-nav a.link { color:var(--muted); text-decoration:none; font-weight:500; position:relative; }
.app-nav a.link:hover { color:var(--accent-deep); }
.btn-primary { --bs-btn-bg:var(--accent); --bs-btn-border-color:var(--accent); --bs-btn-color:#fff;
  --bs-btn-hover-bg:var(--accent-deep); --bs-btn-hover-border-color:var(--accent-deep); --bs-btn-hover-color:#fff;
  --bs-btn-active-bg:var(--accent-ink); --bs-btn-active-border-color:var(--accent-ink); --bs-btn-active-color:#fff; }
.btn-soft { --bs-btn-bg:var(--card); --bs-btn-border-color:var(--soft); --bs-btn-color:var(--accent-deep);
  --bs-btn-hover-bg:var(--soft); --bs-btn-hover-border-color:var(--soft); --bs-btn-hover-color:var(--accent-ink);
  --bs-btn-active-bg:var(--soft); --bs-btn-active-border-color:var(--soft); --bs-btn-active-color:var(--accent-ink); }
.card { border:1px solid var(--soft); border-radius:1.1rem; box-shadow:0 2px 12px rgba(80,100,160,.06); background:var(--card); color:var(--bs-body-color); }
.hero { background:var(--hero); }
.word-title { font-family:Georgia,'Times New Roman',serif; font-size:clamp(2.6rem,6vw,4rem); line-height:1.05; }
.example-box { background:rgba(127,127,127,.08); background:color-mix(in srgb, var(--card) 75%, transparent); border:1px solid color-mix(in srgb, var(--accent) 25%, transparent); border-radius:.9rem; }
.speak { border:1px solid var(--soft); background:var(--card); border-radius:2rem; padding:.1rem .6rem; font-size:1rem; vertical-align:middle; }
.speak:hover { background:var(--soft); }
.xp-bar { height:.85rem; background:var(--soft); border-radius:1rem; }
.xp-bar .progress-bar { background:var(--xp-grad); border-radius:1rem; }
.goal-bar .progress-bar { background:var(--goal-grad); border-radius:1rem; }
.level-chip { width:3.2rem; height:3.2rem; border-radius:50%; display:flex; align-items:center; justify-content:center;
  font-weight:700; font-size:1.3rem; color:#fff; background:var(--chip-grad); }
.stat-tile { background:var(--tile); border:1px solid var(--soft); border-radius:.9rem; padding:.6rem; text-align:center; color:var(--bs-body-color); }
.stat-tile strong { display:block; font-size:1.35rem; color:var(--accent-deep); }
.stat-tile span { font-size:.68rem; letter-spacing:.06em; text-transform:uppercase; color:var(--muted); }
.badge-tile { text-align:center; border:1px solid var(--soft); border-radius:.9rem; padding:.55rem .25rem; background:var(--badge-bg); height:100%; color:var(--bs-body-color); }
.badge-tile .ico { font-size:1.6rem; line-height:1.1; }
.badge-tile .nm { font-size:.68rem; font-weight:600; line-height:1.15; }
.badge-tile.locked { filter:grayscale(1); opacity:.4; background:var(--tile); }
mark { background:#fef3b0; color:inherit; padding:0 .15rem; border-radius:.25rem; }
.sentence-row { border-color:var(--soft) !important; }
.sentence-row .when { font-size:.72rem; color:var(--muted); }
textarea.form-control, input.form-control, select.form-control { border-color:var(--soft); background:var(--tile); color:var(--bs-body-color); }
textarea.form-control:focus, input.form-control:focus, select.form-control:focus { border-color:var(--accent); box-shadow:0 0 0 .2rem color-mix(in srgb, var(--accent) 18%, transparent); }
.table > :not(caption) > * > * { background:transparent; color:var(--bs-body-color); }
.quote { font-size:1.35rem; font-family:Georgia,serif; }
.list-group-item.opt { border-color:var(--soft); border-radius:.8rem !important; margin-bottom:.5rem; cursor:pointer; background:var(--card); color:var(--bs-body-color); }
.list-group-item.opt:hover { background:var(--soft); }
.alert { border-radius:.9rem; }
.text-secondary { color:var(--muted) !important; }
.small.text-secondary, .text-secondary.small { color:var(--muted) !important; }

/* weekly challenges */
.challenge-row { display:flex; align-items:center; gap:.6rem; padding:.4rem 0; border-bottom:1px dashed var(--soft); }
.challenge-row:last-child { border-bottom:none; }
.challenge-row .c-name { font-weight:600; font-size:.85rem; }
.challenge-row .c-desc { font-size:.72rem; color:var(--muted); }
.challenge-row.done .c-name { color:#16a34a; }
[data-theme="midnight"] .challenge-row.done .c-name { color:#4ade80; }
.challenge-row .c-pct { font-size:.72rem; color:var(--muted); min-width:2.4rem; text-align:right; }

/* difficulty + theme pickers */
.picker { display:inline-flex; border:1px solid var(--soft); border-radius:2rem; overflow:hidden; }
.picker button, .picker select { border:none; background:var(--card); color:var(--muted); font-size:.8rem; padding:.25rem .7rem; }
.picker button.on, .picker select:focus { background:var(--accent); color:#fff; }
.picker select { cursor:pointer; }

/* level-up celebration overlay */
.lvlup { position:fixed; inset:0; z-index:2000; display:flex; align-items:center; justify-content:center;
  background:rgba(10,14,30,.55); backdrop-filter:blur(3px); animation:lvlup-fade .3s ease; }
.lvlup-card { background:var(--card); color:var(--bs-body-color); border-radius:1.4rem; padding:2.2rem 2.6rem;
  text-align:center; box-shadow:0 20px 60px rgba(0,0,0,.35); animation:lvlup-pop .55s cubic-bezier(.2,1.6,.4,1); position:relative; overflow:hidden; }
.lvlup-card .big { font-size:3rem; animation:lvlup-wiggle 1s ease-in-out infinite; }
.lvlup-card h2 { margin:.4rem 0 .2rem; }
.confetti { position:absolute; top:-12px; width:9px; height:15px; border-radius:2px; opacity:.95;
  animation:lvlup-fall linear forwards; }
@keyframes lvlup-fade { from{opacity:0} to{opacity:1} }
@keyframes lvlup-pop { 0%{transform:scale(.4);opacity:0} 100%{transform:scale(1);opacity:1} }
@keyframes lvlup-wiggle { 0%,100%{transform:rotate(-8deg) scale(1)} 50%{transform:rotate(8deg) scale(1.15)} }
@keyframes lvlup-fall { to { transform:translateY(110vh) rotate(720deg); opacity:.6; } }

/* submit spinner (shown while the AI grades the sentence) */
.spin { display:inline-block; width:.85em; height:.85em; border:2px solid rgba(255,255,255,.45);
  border-top-color:#fff; border-radius:50%; animation:rot .8s linear infinite;
  vertical-align:-.12em; margin-right:.45em; }
@keyframes rot { to { transform:rotate(360deg); } }

/* emoji challenge */
.emoji-card { background:linear-gradient(160deg, color-mix(in srgb, var(--accent) 10%, var(--card)), var(--card) 55%); }
.emoji-stage { font-size:clamp(2.4rem,9vw,4.2rem); line-height:1.4; padding:.9rem .25rem; }
.emoji-stage span { display:inline-block; animation:emoji-pop .55s cubic-bezier(.2,1.7,.4,1) both; }
.emoji-stage span:nth-child(2){animation-delay:.12s}
.emoji-stage span:nth-child(3){animation-delay:.24s}
.emoji-stage span:nth-child(n+4){animation-delay:.36s}
@keyframes emoji-pop { from{transform:scale(0) rotate(-25deg);opacity:0} to{transform:scale(1) rotate(0);opacity:1} }
.emoji-plus { color:var(--muted); font-weight:700; padding:0 .4rem; }
.emoji-hint { display:inline-block; background:color-mix(in srgb, var(--accent) 12%, var(--card));
  border:1px dashed var(--accent); border-radius:1rem; padding:.35rem 1rem; margin-top:.6rem; }
.lvl-dot { display:inline-block; width:.7rem; height:.7rem; border-radius:50%; margin-right:.15rem; }
.emoji-cheer { font-weight:700; color:var(--accent-deep); margin:.35rem 0 .2rem;
  animation:emoji-pop .5s cubic-bezier(.2,1.7,.4,1) both; }

/* review cards */
.review-card .word-big { font-family:Georgia,serif; font-size:2rem; }
.review-due-pill { font-size:.7rem; }

/* ---------- professional polish ---------- */
body { -webkit-font-smoothing:antialiased; text-rendering:optimizeLegibility; }
a { transition:color .15s ease; }
.card { transition:box-shadow .25s ease, border-color .25s ease; }
.card:hover { box-shadow:0 6px 22px rgba(80,100,160,.10); }
.btn { transition:transform .12s ease, box-shadow .2s ease, background-color .2s ease; }
.btn:active { transform:translateY(1px) scale(.98); }
.btn-soft:hover { box-shadow:0 3px 10px rgba(80,100,160,.12); }
.progress-bar { transition:width .7s cubic-bezier(.2,.8,.3,1); }
.list-group-item.opt { transition:background-color .15s ease, transform .12s ease; }
.list-group-item.opt:active { transform:scale(.99); }
.badge-tile, .stat-tile { transition:transform .18s ease, box-shadow .18s ease; }
.badge-tile:hover, .stat-tile:hover { transform:translateY(-2px); box-shadow:0 5px 14px rgba(80,100,160,.10); }
.app-nav a.link.active { color:var(--accent-deep); font-weight:700; }
.app-nav a.link.active::after { content:""; position:absolute; left:15%; right:15%; bottom:-7px;
  height:2.5px; border-radius:2px; background:var(--accent); }
.user-chip { display:inline-flex !important; align-items:center; gap:.45rem; text-decoration:none;
  padding:.15rem .7rem .15rem .15rem; border:1px solid var(--soft); border-radius:2rem;
  background:var(--card); transition:border-color .15s ease, box-shadow .15s ease; }
.user-chip:hover { border-color:var(--accent); box-shadow:0 2px 8px rgba(80,100,160,.15); color:var(--accent-deep) !important; }
.user-avatar { width:1.7rem; height:1.7rem; border-radius:50%; color:#fff; font-weight:700; font-size:.8rem;
  display:inline-flex; align-items:center; justify-content:center; flex:none;
  box-shadow:inset 0 -2px 4px rgba(0,0,0,.15); }
.user-avatar svg { width:62%; height:62%; }
.user-name { font-weight:600; font-size:.85rem; color:var(--ink); max-width:8rem;
  overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
aside { align-self:flex-start; }
@media (min-width:992px) { aside { position:sticky; top:92px; } }
::selection { background:color-mix(in srgb, var(--accent) 30%, transparent); }

/* toasts */
.toast-wrap { position:fixed; top:84px; right:16px; z-index:2100; display:flex; flex-direction:column; gap:.55rem;
  max-width:min(360px, calc(100vw - 32px)); }
.toast-item { background:var(--card); color:var(--bs-body-color); border:1px solid var(--soft);
  border-left:4px solid var(--accent); border-radius:.85rem; padding:.7rem .9rem;
  box-shadow:0 10px 30px rgba(15,23,42,.18); display:flex; gap:.65rem; align-items:flex-start;
  animation:toast-in .38s cubic-bezier(.2,1.4,.4,1); cursor:pointer; }
.toast-item .t-ico { font-size:1.35rem; line-height:1.1; }
.toast-item .t-title { font-weight:600; font-size:.9rem; line-height:1.25; }
.toast-item .t-sub { font-size:.78rem; color:var(--muted); line-height:1.35; }
.toast-item.gold { border-left-color:#d97706; }
.toast-item.green { border-left-color:#16a34a; }
.toast-item.leaving { transition:opacity .3s ease, transform .3s ease; opacity:0; transform:translateX(30px); }
@keyframes toast-in { from { opacity:0; transform:translateX(48px) scale(.95); } to { opacity:1; transform:none; } }

/* activity heatmap + charts */
.heatmap { display:flex; gap:3px; overflow-x:auto; padding-bottom:4px; }
.heat-col { display:flex; flex-direction:column; gap:3px; }
.heat-cell { width:13px; height:13px; border-radius:3px; background:var(--soft); flex:none; }
.heat-cell.h1 { background:color-mix(in srgb, var(--accent) 30%, var(--soft)); }
.heat-cell.h2 { background:color-mix(in srgb, var(--accent) 55%, var(--soft)); }
.heat-cell.h3 { background:color-mix(in srgb, var(--accent) 78%, var(--soft)); }
.heat-cell.h4 { background:var(--accent); }
.heat-cell.future { visibility:hidden; }
.heat-legend { display:flex; align-items:center; gap:4px; font-size:.7rem; color:var(--muted); }
.chart-box { width:100%; height:auto; display:block; }
.chart-box polyline { fill:none; stroke:var(--accent-deep); stroke-width:2.5; stroke-linecap:round; stroke-linejoin:round; }
.chart-box .area { fill:color-mix(in srgb, var(--accent) 14%, transparent); }
.chart-box .dot { fill:var(--accent-deep); }
.chart-box text { fill:var(--muted); font-size:10px; font-family:inherit; }
"""

JS = """
document.addEventListener('click', function (ev) {
  var b = ev.target.closest('[data-speak]');
  if (!b) return;
  if (!('speechSynthesis' in window)) { alert('Speech is not supported in this browser.'); return; }
  var u = new SpeechSynthesisUtterance(b.dataset.speak);
  u.lang = 'en-US'; u.rate = 0.85;
  speechSynthesis.cancel(); speechSynthesis.speak(u);
});

/* theme switcher: buttons with data-theme-set */
document.addEventListener('click', function (ev) {
  var t = ev.target.closest('[data-theme-set]');
  if (!t) return;
  var theme = t.dataset.themeSet;
  document.documentElement.dataset.theme = theme === 'default' ? '' : theme;
  if (theme === 'default') delete document.documentElement.dataset.theme;
  try { localStorage.setItem('wotd-theme', theme); } catch (err) {}
  document.querySelectorAll('[data-theme-set]').forEach(function (x) {
    x.classList.toggle('on', x === t);
  });
});
(function () {
  try {
    var saved = localStorage.getItem('wotd-theme');
    if (saved && saved !== 'default') document.documentElement.dataset.theme = saved;
    document.querySelectorAll('[data-theme-set]').forEach(function (x) {
      x.classList.toggle('on', x.dataset.themeSet === (saved || 'default'));
    });
  } catch (err) {}
})();

/* level-up celebration overlay (rendered server-side when a level is gained) */
(function () {
  var ov = document.getElementById('lvlup');
  if (!ov) return;
  var colors = ['#6d8dfa', '#a78bfa', '#34d399', '#fbbf24', '#f472b6', '#38bdf8'];
  for (var i = 0; i < 60; i++) {
    var c = document.createElement('div');
    c.className = 'confetti';
    c.style.left = Math.random() * 100 + '%';
    c.style.background = colors[i % colors.length];
    c.style.animationDuration = (2.2 + Math.random() * 2) + 's';
    c.style.animationDelay = (Math.random() * 0.8) + 's';
    ov.querySelector('.lvlup-card').appendChild(c);
  }
  setTimeout(function () { ov.style.transition = 'opacity .5s'; ov.style.opacity = '0';
    setTimeout(function () { ov.remove(); }, 550); }, 4200);
})();

/* toasts: click or auto-dismiss after 6s */
document.querySelectorAll('.toast-item').forEach(function (t) {
  var kill = function () {
    if (t.classList.contains('leaving')) return;
    t.classList.add('leaving');
    setTimeout(function () { t.remove(); }, 320);
  };
  t.addEventListener('click', kill);
  setTimeout(kill, 6000);
});

/* sentence forms: show a spinner while the server (AI) checks the sentence */
document.querySelectorAll('form[action="/submit"], form[action="/edit"]').forEach(function (f) {
  f.addEventListener('submit', function () {
    var b = f.querySelector('button[type="submit"]');
    if (b && !b.disabled) {
      b.disabled = true;
      b.innerHTML = '<span class="spin"></span>Checking your sentence…';
    }
  });
});
"""


def asset(name, cdn):
    """Use a local copy of Bootstrap (./static/) if you put one there, otherwise the CDN."""
    return f"/static/{name}" if (STATIC_DIR / name).is_file() else cdn


def progress_bar(pct, wrapper_class="xp-bar"):
    return (f'<div class="progress {wrapper_class}" role="progressbar" aria-valuenow="{pct}" aria-valuemin="0" '
            f'aria-valuemax="100"><div class="progress-bar" style="width:{pct}%"></div></div>')


def side_html(s, lv, back="/"):
    goal_pct = min(100, int(100 * s["today"] / DAILY_GOAL))
    goal_done = s["today"] >= DAILY_GOAL
    tiles = "".join(
        f'<div class="col-6"><div class="stat-tile"><strong>{v}</strong><span>{l}</span></div></div>'
        for v, l in [(s["total"], "Sentences"), (s["words"], "Words used"),
                     (s["favs"], "Favorites"), (s["accuracy"], "Quiz score")])
    badge_tiles = ""
    for key, icon, name, desc in BADGES:
        have = key in s["badges"]
        tip = f"{name}: {desc}" + ("" if have else " (locked)")
        badge_tiles += (f'<div class="col-4"><div class="badge-tile{"" if have else " locked"}" title="{e(tip)}">'
                        f'<div class="ico">{icon}</div><div class="nm">{e(name)}</div></div></div>')
    return f"""
  <div class="card mb-4"><div class="card-body">
    <div class="d-flex align-items-center gap-3 mb-3">
      <div class="level-chip">{lv['level']}</div>
      <div><div class="fw-semibold fs-5 lh-1">{e(lv['title'])}</div>
        <div class="small text-secondary">{lv['xp']} XP total</div></div>
    </div>
    {progress_bar(lv['pct'])}
    <div class="small text-secondary mt-2">{lv['to_next']} XP to level {lv['level'] + 1}</div>
  </div></div>

  <div class="card mb-4"><div class="card-body">
    <div class="d-flex justify-content-between align-items-center mb-2">
      <h2 class="h6 mb-0">🎯 Daily goal</h2>
      <span class="badge rounded-pill bg-success-subtle text-success-emphasis">{min(s['today'], DAILY_GOAL)}/{DAILY_GOAL}</span>
    </div>
    {progress_bar(goal_pct, "xp-bar goal-bar")}
    <div class="small text-secondary mt-2">{"✅ Goal complete! Come back tomorrow to keep your streak." if goal_done else f"Write {DAILY_GOAL - s['today']} more sentence(s) today for +{XP['goal']} XP."}</div>
    <div class="d-flex align-items-center gap-2 mt-3">
      <span class="fs-3 lh-1">🔥</span><div><div class="fw-semibold lh-1">{s['streak']}-day streak</div>
      <div class="small text-secondary">{"Keep it going!" if s['streak'] else "Write a sentence to start one"}</div></div>
    </div>
  </div></div>

  <div class="card mb-4"><div class="card-body"><div class="row g-2">{tiles}</div></div></div>

  <div class="card mb-4"><div class="card-body">
    <h2 class="h6 mb-1">🏅 Badges <span class="text-secondary fw-normal">({len(s['badges'])}/{len(BADGES)})</span></h2>
    <div class="row g-2 mt-1">{badge_tiles}</div>
  </div></div>

  <div class="card mb-4"><div class="card-body">
    <h2 class="h6 mb-1">📅 Weekly challenges <span class="text-secondary fw-normal">({week_key()})</span></h2>
    <div class="small text-secondary mb-2">Finish one for <b>+{XP['challenge']} XP</b></div>
    {"".join(
        f'<div class="challenge-row{" done" if c["done"] else ""}">'
        f'<span>{"✅" if c["done"] else c["icon"]}</span>'
        f'<div class="flex-grow-1"><div class="c-name">{e(c["name"])}</div>'
        f'<div class="c-desc">{e(c["desc"])}</div>'
        f'{progress_bar(int(100 * c["cur"] / c["target"])) if not c["done"] else ""}</div>'
        f'<span class="c-pct">{c["cur"]}/{c["target"]}</span></div>'
        for c in weekly_status())}
  </div></div>

  <div class="card mb-4"><div class="card-body">
    <h2 class="h6 mb-2">⚙️ Difficulty</h2>
    <form method="post" action="/settings">
      <input type="hidden" name="back" value="{e(back)}">
      <select class="form-select form-select-sm mb-2" name="difficulty" onchange="this.form.submit()">
        {"".join(
            f'<option value="{k}"{" selected" if k == get_difficulty() else ""}>{k.capitalize()} — {desc}</option>'
            for k, desc in [
                ("easy", "full quiz hints · {0}-word sentences".format(DIFFICULTIES["easy"][1])),
                ("medium", "part-of-speech hints only · {0}-word sentences".format(DIFFICULTIES["medium"][1])),
                ("hard", "no hints · {0}-word sentences".format(DIFFICULTIES["hard"][1])),
            ])}
      </select>
    </form>
    <div class="small text-secondary">Changes quiz hints and the minimum sentence length.</div>
  </div></div>

  <div class="card mb-4"><div class="card-body">
    <details><summary class="fw-semibold">How to earn XP</summary>
      <ul class="small text-secondary mt-2 mb-0 ps-3">
        <li>Save a sentence: <b>+{XP['sentence']}</b></li>
        <li>First sentence with a new word: <b>+{XP['new_word']}</b></li>
        <li>Sentence of {LONG_SENTENCE_WORDS}+ words: <b>+{XP['long']}</b></li>
        <li>Reach the daily goal: <b>+{XP['goal']}</b></li>
        <li>Right quiz answer: <b>+{XP['quiz']}</b></li>
        <li>Weekly challenge: <b>+{XP['challenge']}</b></li>
      </ul></details>
  </div></div>"""


def layout(body, title="DailyVocab", side=True, current_path="/"):
    s = get_stats()
    lv = level_info(s["xp"])
    page_title = APP_NAME if title == APP_NAME else f"{title} · {APP_NAME}"
    with db() as conn:
        me = conn.execute("SELECT name, color FROM users WHERE id = ?", (current_uid(),)).fetchone()
    uname = me["name"] if me else "You"
    ucolor = me["color"] if me else USER_COLORS[0]
    user_chip = (f'<a class="user-chip link" href="/account" title="Your account — {e(uname)}">'
                 f'<span class="user-avatar" style="background:{e(ucolor)}">{PERSON_SVG}</span>'
                 f'<span class="user-name">{e(uname)}</span></a>')
    here = current_path.split("?", 1)[0].rstrip("/") or "/"

    def navlink(href, label):
        active = " active" if here == href else ""
        return f'<a class="link{active}" href="{href}">{label}</a>'

    nav_links = "".join(navlink(h, l) for h, l in [
        ("/", "Today"), ("/words", "Words"), ("/quiz", "Quiz"), ("/review", "Review"),
        ("/progress", "Progress"), ("/export.csv", "Export")])
    css, js = asset("bootstrap.min.css", BOOTSTRAP_CSS_CDN), asset("bootstrap.bundle.min.js", BOOTSTRAP_JS_CDN)
    main_cls, aside = "col-12", ""
    if side:
        main_cls = "col-lg-8 col-xl-9"
        aside = f'<aside class="col-lg-4 col-xl-3">{side_html(s, lv, back=current_path)}</aside>'
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(page_title)}</title>
<link rel="stylesheet" href="{css}">
<style>{CSS}</style></head>
<body>
<nav class="app-nav sticky-top py-2"><div class="container-fluid px-3 px-lg-5 d-flex flex-wrap align-items-center gap-3">
  <a class="brand fs-5 me-auto d-inline-flex align-items-center gap-2" href="/">{logo_svg(32)}<span>DailyVocab</span></a>
  <div class="d-flex flex-wrap gap-3">{nav_links}{user_chip}</div>
  <div class="picker" role="group" aria-label="Theme">
    <button type="button" data-theme-set="default" title="Default theme">⚪</button>
    <button type="button" data-theme-set="midnight" title="Midnight theme">🌙</button>
    <button type="button" data-theme-set="forest" title="Forest theme">🌲</button>
    <button type="button" data-theme-set="sunset" title="Sunset theme">🌅</button>
  </div>
  <span class="badge rounded-pill bg-primary-subtle text-primary-emphasis fs-6 fw-semibold">Lv {lv['level']} · {lv['xp']} XP · 🔥 {s['streak']}</span>
</div></nav>
<main class="container-fluid px-3 px-lg-5 py-4"><div class="row g-4">
  <section class="{main_cls}">{body}</section>{aside}
</div></main>
<script src="{js}"></script><script>{JS}</script></body></html>"""


def alert(message, kind="danger"):
    return f'<div class="alert alert-{kind}" role="alert">{e(message)}</div>' if message else ""


def _toast(ico, title, sub="", kind=""):
    sub_html = f'<div class="t-sub">{sub}</div>' if sub else ""
    return (f'<div class="toast-item {kind}"><div class="t-ico">{ico}</div>'
            f'<div><div class="t-title">{title}</div>{sub_html}</div></div>')


def celebrate(head, xp=0, lvl=None, badge_keys=(), goal=False):
    """Reward feedback as stacked toast notifications (+ a big overlay on level-up)."""
    toasts = [_toast("🎉", e(head))]
    if xp:
        toasts.append(_toast("⚡", f"+{xp} XP", "Added to your total", "gold"))
    if goal:
        toasts.append(_toast("🎯", "Daily goal reached!", f"+{XP['goal']} XP bonus", "green"))
    if lvl:
        toasts.append(_toast("⬆️", f"Level {lvl}: {e(title_for(lvl))}", "Keep it up!", "gold"))
    for k in badge_keys:
        icon, name, desc = BADGE_INFO[k]
        toasts.append(_toast(icon, f"Badge unlocked: {e(name)}", e(desc), "green"))
    overlay = ""
    if lvl:
        overlay = (f'<div class="lvlup" id="lvlup"><div class="lvlup-card">'
                   f'<div class="big">🎉</div><h2 class="h3 mb-0">Level {lvl}!</h2>'
                   f'<div class="text-secondary">You are now a {e(title_for(lvl))}</div></div></div>')
    return f'<div class="toast-wrap">{"".join(toasts)}</div>{overlay}'


def celebrate_from_query(query):
    """Rebuild the reward banner from the flags set in the redirect URL."""
    def num(key):
        try:
            return int(query.get(key, 0))
        except ValueError:
            return 0
    keys = [k for k in query.get("badges", "").split(",") if k in BADGE_INFO]
    if "saved" in query:
        return celebrate("Nice one! Your sentence was saved.", num("xp"), num("lvl") or None, keys, query.get("goal") == "1")
    if keys:
        return celebrate("Badge unlocked!", 0, None, keys)
    return ""


def highlight(sentence, word):
    """Escape the sentence and wrap the target word in <mark>."""
    return re.sub(word_pattern(word), lambda m: f"<mark>{m.group(0)}</mark>", e(sentence), flags=re.IGNORECASE)


REWARD_KEYS = {"saved", "xp", "lvl", "badges", "goal", "warn"}


def clean_back(path):
    """Current URL without the one-time reward flags."""
    u = urlparse(path)
    kept = [(k, v) for k, v in parse_qsl(u.query) if k not in REWARD_KEYS]
    return u.path + ("?" + urlencode(kept) if kept else "")


def safe_back(value):
    return value if value and value.startswith("/") and not value.startswith("//") else "/"


# ------------------------------------------------------------------- pages
def render_main(index, back, banner="", error="", draft="", q="", fav_only=False, warn=""):
    words_list = list(word_index().keys())
    word = words_list[index] if index < len(words_list) else None
    if not word:
        word, phon, pos, definition, example = WORDS[0]  # fallback
    else:
        entry = get_word_entry(word)
        word, phon, pos, definition, example = entry if entry else (word, "", "", "", "")
    today_index = word_of_the_day_index()
    # today_index is an index into WORDS; we need to find its position in the merged list
    today_word = WORDS[today_index][0]
    today_merged_index = word_index().get(today_word, 0)

    sql, params = "SELECT * FROM sentences WHERE user_id = ?", [current_uid()]
    if q:
        sql += " AND (word LIKE ? OR sentence LIKE ?)"
        params += [f"%{q}%", f"%{q}%"]
    if fav_only:
        sql += " AND favorite = 1"
    sql += " ORDER BY id DESC"
    with db() as conn:
        rows = conn.execute(sql, params).fetchall()

    items = ""
    for r in rows:
        star = "★" if r["favorite"] else "☆"
        items += f"""<li class="list-group-item sentence-row px-0 d-flex justify-content-between gap-3">
          <div><a class="fw-semibold text-decoration-none" href="/?i={word_index().get(r['word'], index)}">{e(r['word'])}</a>
            — {highlight(r['sentence'], r['word'])}<div class="when">{e(r['created_at'])}</div></div>
          <div class="d-flex align-items-start gap-1 flex-shrink-0">
            <form method="post" action="/fav"><input type="hidden" name="id" value="{r['id']}">
              <input type="hidden" name="back" value="{e(back)}">
              <button class="btn btn-sm btn-soft" title="Favorite">{star}</button></form>
            <a class="btn btn-sm btn-soft" href="/edit?id={r['id']}">Edit</a>
            <form method="post" action="/delete" onsubmit="return confirm('Delete this sentence?')">
              <input type="hidden" name="id" value="{r['id']}"><input type="hidden" name="back" value="{e(back)}">
              <button class="btn btn-sm btn-soft text-danger">✕</button></form>
          </div></li>"""
    if not items:
        items = '<li class="list-group-item px-0 text-secondary">' + (
            "Nothing matches your filter." if (q or fav_only) else "No sentences yet. Write your first one!") + "</li>"

    label = "Word of the day" if index == today_merged_index else "Word"
    prev_i, next_i = (index - 1) % len(words_list), (index + 1) % len(words_list)
    today_btn = "" if index == today_merged_index else f'<a class="btn btn-sm btn-soft" href="/?i={today_merged_index}">★ Today\'s word</a>'
    clear = f'<a class="btn btn-sm btn-link text-secondary" href="/?i={index}">clear</a>' if (q or fav_only) else ""

    body = f"""
  {banner}
  {alert(warn, "info") if warn else ""}
  <div class="card hero border-0 mb-4"><div class="card-body p-4 p-lg-5"><div class="row g-4 align-items-center">
    <div class="col-md-7">
      <div class="text-uppercase small text-secondary fw-semibold mb-2">{label} · {index + 1} of {len(words_list)}</div>
      <h1 class="word-title mb-1">{e(word)} <button class="speak" data-speak="{e(word)}" title="Hear the word" type="button">🔊</button></h1>
      <div class="text-secondary fs-5">{e(phon)}</div>
      <div class="text-primary fst-italic mt-3">{e(pos)}</div>
      <p class="fs-5 mb-0">{e(definition)}</p>
    </div>
    <div class="col-md-5">
      <div class="example-box p-3">
        <div class="small text-secondary fw-semibold mb-1">EXAMPLE</div>
        “{highlight(example, word)}”
        <button class="speak ms-1" data-speak="{e(example)}" title="Hear the example" type="button">🔊</button>
      </div>
      <div class="d-flex flex-wrap gap-2 mt-3">
        <a class="btn btn-sm btn-soft" href="/?i={prev_i}">← Previous</a>
        <a class="btn btn-sm btn-soft" href="/?i={next_i}">Next →</a>
        <a class="btn btn-sm btn-soft" href="/random">🎲 Random</a>{today_btn}
        <form method="post" action="/flag" class="d-inline">
          <input type="hidden" name="i" value="{index}"><input type="hidden" name="back" value="{e(back)}">
          <button class="btn btn-sm btn-soft" type="submit" title="Add to spaced-repetition review">🔁 Review</button></form>
      </div>
    </div>
  </div></div></div>

  <div class="row g-4">
    <div class="col-xl-5"><div class="card h-100"><div class="card-body">
      <h2 class="h5">✍️ Use “{e(word)}” in your own sentence</h2>
      <p class="small text-secondary">+{XP['sentence']} XP per sentence · +{XP['new_word']} for a new word · +{XP['long']} for {LONG_SENTENCE_WORDS}+ words · 🤖 grammar &amp; word-usage checked</p>
      {alert(error)}
      <form method="post" action="/submit">
        <input type="hidden" name="i" value="{index}">
        <textarea class="form-control mb-3" name="sentence" rows="5" maxlength="{MAX_LEN}" placeholder="Write your sentence here…" required>{e(draft)}</textarea>
        <button class="btn btn-primary px-4" type="submit">Check &amp; save</button>
      </form>
    </div></div></div>

    <div class="col-xl-7"><div class="card h-100"><div class="card-body">
      <h2 class="h5 mb-3">My sentences <span class="badge rounded-pill bg-primary-subtle text-primary-emphasis">{len(rows)}</span></h2>
      <form class="d-flex flex-wrap gap-2 align-items-center mb-2" method="get" action="/">
        <input type="hidden" name="i" value="{index}">
        <input class="form-control form-control-sm w-auto flex-grow-1" type="search" name="q" value="{e(q)}" placeholder="Search words or sentences…">
        <div class="form-check mb-0"><input class="form-check-input" type="checkbox" name="fav" value="1" id="fav" {"checked" if fav_only else ""}>
          <label class="form-check-label small" for="fav">★ favorites</label></div>
        <button class="btn btn-sm btn-primary" type="submit">Filter</button>{clear}
      </form>
      <ul class="list-group list-group-flush">{items}</ul>
    </div></div></div>
  </div>"""
    return layout(body, word, current_path=back)


def word_add_card():
    """The 'add a custom word' card: AI-assisted form plus a no-AI manual fallback."""
    return f"""<div class="card mb-3"><div class="card-body">
    <h2 class="h5 mb-3">Add a custom word</h2>
    <p class="small text-secondary">Type a word you want to learn. The AI will validate it and generate its phonetic, part of speech, definition, and example.</p>
    <form method="post" action="/words/add" id="word-add-form">
      <div class="row g-2 align-items-center">
        <div class="col-auto"><input class="form-control" type="text" name="word" placeholder="Enter a word…" required></div>
        <div class="col-auto"><button class="btn btn-primary" type="submit" id="word-add-btn">Add word</button></div>
      </div>
    </form>
    <details class="mt-3"><summary class="small text-secondary" style="cursor:pointer">AI offline? Add the word manually</summary>
      <form method="post" action="/words/add" class="row g-2 mt-2">
        <input type="hidden" name="manual" value="1">
        <div class="col-12 col-md-4"><input class="form-control form-control-sm" name="word" placeholder="Word *" required></div>
        <div class="col-6 col-md-2"><input class="form-control form-control-sm" name="phonetic" placeholder="Phonetic /.../"></div>
        <div class="col-6 col-md-2"><input class="form-control form-control-sm" name="pos" placeholder="Part of speech"></div>
        <div class="col-12"><input class="form-control form-control-sm" name="definition" placeholder="Definition"></div>
        <div class="col-12"><input class="form-control form-control-sm" name="example" placeholder="Example sentence (optional — a default is generated)"></div>
        <div class="col-12"><button class="btn btn-sm btn-soft" type="submit">Add manually</button></div>
      </form>
    </details>
    <script>
      (function() {{
        const form = document.getElementById('word-add-form');
        const btn = document.getElementById('word-add-btn');
        if (form && btn) {{
          form.addEventListener('submit', function() {{
            btn.disabled = true;
            btn.innerHTML = '<span class="spinner-border spinner-border-sm" role="status"></span> Checking…';
          }});
        }}
      }})();
    </script>
  </div></div>"""


def render_words_error(error):
    """Render the words page with an error message."""
    # Reuse render_words but inject the error into the banner
    with db() as conn:
        counts = {r["word"]: r["n"] for r in conn.execute(
            "SELECT word, COUNT(*) n FROM sentences WHERE user_id = ? GROUP BY word", (current_uid(),))}
        custom = {r["word"]: r for r in conn.execute(
            "SELECT word, phonetic, pos, definition, example FROM custom_words WHERE user_id = ?", (current_uid(),))}
    today_index = word_of_the_day_index()
    today_word = WORDS[today_index][0]
    today_merged_index = word_index().get(today_word, 0)
    wi = word_index()
    words_list = list(wi.keys())
    rows = ""
    for i, word in enumerate(words_list):
        n = counts.get(word, 0)
        status = (f'<span class="badge rounded-pill bg-success-subtle text-success-emphasis">✓ {n}</span>' if n
                  else '<span class="text-secondary small">–</span>')
        star = " ★" if i == today_merged_index else ""
        custom_tag = '<span class="badge rounded-pill bg-info-subtle text-info-emphasis ms-1">custom</span>' if word in custom else ""
        entry = get_word_entry(word)
        if entry:
            _, phon, pos, definition, _ = entry
        else:
            phon, pos, definition = "", "", ""
        rows += (f'<tr><td class="text-secondary">{i + 1}</td><td><a class="fw-semibold text-decoration-none" href="/?i={i}">{e(word)}</a>{star}{custom_tag}</td>'
                 f'<td class="text-secondary">{e(phon)}</td><td class="fst-italic">{e(pos)}</td>'
                 f'<td class="d-none d-md-table-cell">{e(definition)}</td><td class="text-end">{status}</td></tr>')
    total_words = len(words_list)
    done = sum(1 for w in words_list if counts.get(w))
    pct = int(100 * done / total_words) if total_words else 0
    body = f"""{alert(error, "danger")}
  {word_add_card()}

  <div class="card"><div class="card-body">
    <div class="d-flex flex-wrap justify-content-between align-items-center gap-3 mb-3">
      <h1 class="h4 mb-0">All words</h1>
      <div style="min-width:240px" class="flex-grow-1 flex-md-grow-0">
        <div class="small text-secondary mb-1">You've practiced {done} of {total_words} words</div>{progress_bar(pct)}</div>
    </div>
    <div class="table-responsive"><table class="table table-hover align-middle mb-0">
      <thead><tr><th>#</th><th>Word</th><th>Phonetic</th><th>Type</th><th class="d-none d-md-table-cell">Definition</th><th class="text-end">Sentences</th></tr></thead>
      <tbody>{rows}</tbody></table></div>
  </div></div>"""
    return layout(body, "All words", current_path="/words")


def render_words(added=None):
    with db() as conn:
        counts = {r["word"]: r["n"] for r in conn.execute(
            "SELECT word, COUNT(*) n FROM sentences WHERE user_id = ? GROUP BY word", (current_uid(),))}
        custom = {r["word"]: r for r in conn.execute(
            "SELECT word, phonetic, pos, definition, example FROM custom_words WHERE user_id = ?", (current_uid(),))}
    today_index = word_of_the_day_index()
    today_word = WORDS[today_index][0]
    today_merged_index = word_index().get(today_word, 0)
    wi = word_index()
    words_list = list(wi.keys())
    rows = ""
    for i, word in enumerate(words_list):
        n = counts.get(word, 0)
        status = (f'<span class="badge rounded-pill bg-success-subtle text-success-emphasis">✓ {n}</span>' if n
                  else '<span class="text-secondary small">–</span>')
        star = " ★" if i == today_merged_index else ""
        custom_tag = '<span class="badge rounded-pill bg-info-subtle text-info-emphasis ms-1">custom</span>' if word in custom else ""
        entry = get_word_entry(word)
        if entry:
            _, phon, pos, definition, _ = entry
        else:
            phon, pos, definition = "", "", ""
        rows += (f'<tr><td class="text-secondary">{i + 1}</td><td><a class="fw-semibold text-decoration-none" href="/?i={i}">{e(word)}</a>{star}{custom_tag}</td>'
                 f'<td class="text-secondary">{e(phon)}</td><td class="fst-italic">{e(pos)}</td>'
                 f'<td class="d-none d-md-table-cell">{e(definition)}</td><td class="text-end">{status}</td></tr>')
    total_words = len(words_list)
    done = sum(1 for w in words_list if counts.get(w))
    pct = int(100 * done / total_words) if total_words else 0
    body = f"""{alert(f'Word “{e(added)}” added successfully! 🎉', 'success') if added else ''}
{word_add_card()}

  <div class="card"><div class="card-body">
    <div class="d-flex flex-wrap justify-content-between align-items-center gap-3 mb-3">
      <h1 class="h4 mb-0">All words</h1>
      <div style="min-width:240px" class="flex-grow-1 flex-md-grow-0">
        <div class="small text-secondary mb-1">You've practiced {done} of {total_words} words</div>{progress_bar(pct)}</div>
    </div>
    <div class="table-responsive"><table class="table table-hover align-middle mb-0">
      <thead><tr><th>#</th><th>Word</th><th>Phonetic</th><th>Type</th><th class="d-none d-md-table-cell">Definition</th><th class="text-end">Sentences</th></tr></thead>
      <tbody>{rows}</tbody></table></div>
  </div></div>"""
    return layout(body, "All words", current_path="/words")


# ------------------------------------------------------------- emoji challenge
# level -> (button label, dot color, XP reason)
EMOJI_LEVELS = {
    "easy":   ("🟢 Easy",   "#22c55e", "emoji_easy"),
    "medium": ("🟡 Medium", "#eab308", "emoji_medium"),
    "hard":   ("🔴 Hard",   "#ef4444", "emoji_hard"),
}
# (id, level, emojis, acceptable answers, hint)
EMOJI_PUZZLES = [
    # --- easy: one emoji, one word ---
    ("e1",  "easy", ["🌧️"], ["rain"], "It falls from the clouds."),
    ("e2",  "easy", ["❄️"], ["snow"], "It is cold and white — you can build a snowman with it."),
    ("e3",  "easy", ["🌈"], ["rainbow"], "It appears in the sky after the rain."),
    ("e4",  "easy", ["🍎"], ["apple"], "A crunchy red or green fruit."),
    ("e5",  "easy", ["🐱"], ["cat"], "A small furry pet that says meow."),
    ("e6",  "easy", ["🍕"], ["pizza"], "A cheesy Italian dish you slice into triangles."),
    ("e7",  "easy", ["🌙"], ["moon", "crescent moon"], "It glows in the night sky."),
    ("e8",  "easy", ["⚽"], ["soccer", "football"], "The world's most popular sport."),
    ("e9",  "easy", ["📚"], ["books", "book", "reading"], "You open them to learn."),
    ("e10", "easy", ["🌳"], ["tree", "oak"], "It has a trunk and leaves."),
    ("e11", "easy", ["🐟"], ["fish"], "It swims underwater."),
    ("e12", "easy", ["☀️"], ["sun", "sunshine"], "It rises in the morning."),
    ("e13", "easy", ["🐶"], ["dog", "puppy"], "A loyal pet that barks."),
    ("e14", "easy", ["🚗"], ["car", "automobile"], "It has four wheels and drives on roads."),
    # --- medium: emoji pairs, compound words & expressions ---
    ("m1",  "medium", ["🌞", "🌸"], ["spring"], "The season when flowers bloom."),
    ("m2",  "medium", ["🐝", "🍯"], ["honey", "honeybee"], "What bees make."),
    ("m3",  "medium", ["☀️", "🌻"], ["sunflower"], "A tall yellow flower that follows the sun."),
    ("m4",  "medium", ["🦁", "👑"], ["king", "lion"], "The ruler of the jungle."),
    ("m5",  "medium", ["👁️", "❤️", "🐝"], ["i love you", "i love u", "love you"], "Say it with your eyes, your heart and a bee."),
    ("m6",  "medium", ["🌊", "🏖️"], ["beach", "seaside", "seashore"], "Sand, waves and sunshine."),
    ("m7",  "medium", ["🐭", "🧀"], ["cheese"], "What a mouse loves to nibble."),
    ("m8",  "medium", ["🥛", "🍪"], ["milk and cookies", "cookies and milk"], "A classic bedtime snack."),
    ("m9",  "medium", ["🌴", "🏝️"], ["island", "tropical island"], "Land surrounded by water, with palm trees."),
    ("m10", "medium", ["🪥", "🦷"], ["toothbrush"], "You use it to clean your teeth."),
    ("m11", "medium", ["🧠", "💡"], ["brainstorm", "brain storm"], "A bright idea pops into your head."),
    ("m12", "medium", ["🎂", "🎈"], ["birthday", "birthday party"], "Cake, candles and balloons."),
    ("m13", "medium", ["☕", "😴"], ["tired", "sleepy", "exhausted"], "Coffee hasn't helped yet."),
    ("m14", "medium", ["🎣", "🐟"], ["fishing", "go fishing"], "What you do with a rod by the water."),
    ("m15", "medium", ["🍔", "🍟"], ["fast food", "junk food"], "Burgers and fries from a restaurant."),
    ("m16", "medium", ["🌧️", "☂️"], ["umbrella", "raincoat"], "You open it when it rains."),
    ("m17", "medium", ["📱", "💬"], ["texting", "text message", "text"], "Sending short written messages."),
    # --- hard: idioms, proverbs & longer expressions ---
    ("h1",  "hard", ["🐷", "✈️"], ["when pigs fly", "pigs fly"], "Something that will never happen."),
    ("h2",  "hard", ["🌧️", "🐱", "🐶"], ["raining cats and dogs", "cats and dogs"], "It's raining very heavily."),
    ("h3",  "hard", ["😊", "🌕"], ["over the moon", "on cloud nine"], "You feel extremely happy."),
    ("h4",  "hard", ["🐱", "🐭"], ["cat and mouse", "cat and mouse game"], "A game of chase where one side keeps escaping."),
    ("h5",  "hard", ["🧊", "🔨"], ["break the ice", "breaking the ice", "ice breaker"], "Making strangers feel comfortable."),
    ("h6",  "hard", ["🍎", "👁️"], ["apple of my eye", "the apple of my eye"], "Someone you love more than anything."),
    ("h7",  "hard", ["🐑", "😴"], ["counting sheep", "count sheep"], "What you do to fall asleep."),
    ("h8",  "hard", ["🐟", "🐟", "🐠"], ["school of fish", "a school of fish", "school"], "A group of fish swimming together."),
    ("h9",  "hard", ["🐜", "🦗"], ["ant and the grasshopper", "the ant and the grasshopper", "ant and grasshopper"], "A famous fable about work and play."),
    ("h10", "hard", ["🌉", "🔥", "💔"], ["burning bridges", "burn bridges", "burning bridge"], "Destroying a relationship forever."),
    ("h11", "hard", ["🥚", "🪺"], ["nest egg", "a nest egg"], "Money saved for the future."),
    ("h12", "hard", ["🍌", "👣"], ["banana peel", "banana skin", "slip on a banana peel", "slipping on a banana peel"], "Something slippery you might fall on."),
    ("h13", "hard", ["🐺", "🌕"], ["werewolf", "wolf man", "man wolf"], "A creature that turns into a wolf at night."),
    ("h14", "hard", ["🐍", "🌿"], ["snake in the grass", "a snake in the grass"], "A hidden enemy or traitor."),
]
EMOJI_CHEERS = [
    "Cracked it! 🧠✨", "Emoji detective for the win! 🕵️", "Vocabulary superstar! 🌟",
    "Too easy for you! 😎", "Your brain is a supercomputer! 💻", "Decoding like a pro! 🏆",
]
EMOJI_ENCOURAGEMENT = [
    "So close! The answer is yours to remember now. 📚", "Every wrong guess makes the right one stick. 💪",
    "Don't give up — tricky emojis build real vocabulary! 🧗", "Mistakes are how polyglots are made! 🌍",
    "One more puzzle and it'll click! 🎯", "You learned something new — that's a win too! 🌱",
]

EMOJI_PUZZLES = [{"id": p[0], "level": p[1], "emojis": p[2], "answers": p[3], "hint": p[4]}
                 for p in EMOJI_PUZZLES]


def norm_guess(text):
    """Normalize a free-text guess for comparison: lowercase, letters/digits/spaces only."""
    return " ".join(re.sub(r"[^a-z0-9 ]+", " ", text.lower()).split())


def find_emoji_puzzle(pid):
    return next((p for p in EMOJI_PUZZLES if p["id"] == pid), None)


def emoji_puzzle_correct(guess, puzzle):
    g = norm_guess(guess)
    return any(g == norm_guess(a) for a in puzzle["answers"])


def emoji_display(puzzle):
    """Render the puzzle's emojis as a row of pop-in spans separated by '+'."""
    return "<span class='emoji-plus'>+</span>".join(
        f"<span>{e(em)}</span>" for em in puzzle["emojis"])


def render_emoji_game(level="medium", puzzle_id=None, guess="", result=None, error="", hint=False):
    """Emoji Challenge. result=None -> play round; otherwise the verdict is shown."""
    if level not in EMOJI_LEVELS:
        level = "medium"
    picker = " ".join(
        f'<a class="btn btn-sm {"btn-primary" if k == level else "btn-soft"}" '
        f'href="/quiz/emoji?level={k}">{lbl}</a>'
        for k, (lbl, _, _) in EMOJI_LEVELS.items())

    if result:
        puzzle, correct = result["puzzle"], result["correct"]
        lvl_label, _, xp_key = EMOJI_LEVELS[puzzle["level"]]
        if correct:
            r = result["reward"]
            banner = celebrate(f"Correct! “{e(puzzle['answers'][0])}” — nicely decoded! 🎉",
                               r["xp"], r["lvl"], r["badges"])
        else:
            banner = alert(f"Not quite — “{e(result['guess'])}” isn't it. "
                           f"The answer is “{e(puzzle['answers'][0])}”.")
        cheer = random.choice(EMOJI_CHEERS if correct else EMOJI_ENCOURAGEMENT)
        body = f"""{banner}<div class="card emoji-card"><div class="card-body p-4 text-center">
    <div class="emoji-stage mb-2">{emoji_display(puzzle)}</div>
    <p class="emoji-cheer">{e(cheer)}</p>
    <p class="small text-secondary">+{XP[xp_key]} XP for a correct {lvl_label} answer</p>
    <div class="d-flex flex-wrap justify-content-center gap-2 mt-3">
      <a class="btn btn-primary" href="/quiz/emoji?level={puzzle['level']}">Next puzzle →</a>
      <a class="btn btn-soft" href="/quiz">Back to quiz</a>
    </div>
  </div></div>"""
        return layout(body, "Emoji Challenge", current_path="/quiz")

    puzzle = find_emoji_puzzle(puzzle_id) if puzzle_id else None
    if puzzle is None or puzzle["level"] != level:
        pool = [p for p in EMOJI_PUZZLES if p["level"] == level]
        puzzle = random.choice(pool)
    _, lvl_color, xp_key = EMOJI_LEVELS[level]
    hint_html = (f'<div class="emoji-hint">💡 {e(puzzle["hint"])}</div>' if hint else "")
    hint_btn = "" if hint else (
        f'<a class="btn btn-sm btn-soft" href="/quiz/emoji?p={e(puzzle["id"])}&level={level}&hint=1">💡 Hint</a>')
    body = f"""{alert(error) if error else ""}<div class="card emoji-card"><div class="card-body p-4 text-center">
    <h1 class="h4 mb-1">😀 Emoji Challenge</h1>
    <p class="small text-secondary mb-0">What English word or expression do these emojis mean?</p>
    <div class="emoji-stage">{emoji_display(puzzle)}</div>
    {hint_html}
    <form method="post" action="/quiz/emoji" class="d-flex flex-wrap justify-content-center align-items-center gap-2 mt-2">
      <input type="hidden" name="p" value="{e(puzzle["id"])}">
      <input type="hidden" name="level" value="{level}">
      <input class="form-control text-center" style="max-width:20rem" name="guess" maxlength="60"
        placeholder="Type your guess…" value="{e(guess)}" autocomplete="off" required>
      <button class="btn btn-primary px-4" type="submit">Check</button>
    </form>
    <div class="d-flex flex-wrap justify-content-center gap-2 mt-3">
      {hint_btn}
      <a class="btn btn-sm btn-soft" href="/quiz/emoji?level={level}">🔀 New puzzle</a>
      <a class="btn btn-sm btn-soft" href="/quiz">Back to quiz</a>
    </div>
    <div class="d-flex flex-wrap justify-content-center gap-2 mt-3">{picker}</div>
    <p class="small text-secondary mt-3 mb-0">
      <span class="lvl-dot" style="background:{lvl_color}"></span> {e(EMOJI_LEVELS[level][0])} · +{XP[xp_key]} XP for a correct answer</p>
  </div></div>"""
    return layout(body, "Emoji Challenge", current_path="/quiz")


def render_quiz(result=None):
    """result=None -> new question. Otherwise a dict describing the answered question."""
    if result:
        idx = result["idx"]
        words_list = list(word_index().keys())
        word = words_list[idx]
        entry = get_word_entry(word)
        word, _, _, definition, example = entry if entry else (word, "", "", "", "")
        if result["correct"]:
            r = result["reward"]
            banner = celebrate(f"Correct! It was “{word}”.", r["xp"], r["lvl"], r["badges"])
        else:
            banner = alert(f"Not quite. You chose “{result['choice']}”, but the answer is “{word}”.")
            if result["reward"]["badges"]:
                banner += celebrate("Badge unlocked!", 0, None, result["reward"]["badges"])
        body = f"""{banner}<div class="card"><div class="card-body p-4">
    <h1 class="h4 mb-3">🧠 Quiz</h1>
    <p class="quote">“{highlight(example, word)}”</p>
    <p><i>{e(word)}</i> — {e(definition)}</p>
    <a class="btn btn-primary" href="/quiz">Next question →</a>
    <a class="btn btn-soft" href="/?i={idx}">Write a sentence with it</a>
  </div></div>"""
        return layout(body, "Quiz", current_path="/quiz")

    words_list = list(word_index().keys())
    idx = random.randrange(len(words_list))
    options = [idx] + random.sample([i for i in range(len(words_list)) if i != idx], 3)
    random.shuffle(options)
    word = words_list[idx]
    entry = get_word_entry(word)
    word, _, pos, definition, example = entry if entry else (word, "", "", "", "")
    blanked = re.sub(word_pattern(word), "_____", e(example), flags=re.IGNORECASE)
    radios = "".join(
        f'<label class="list-group-item opt"><input class="form-check-input me-2" type="radio" name="choice" '
        f'value="{e(words_list[o])}" required> {e(words_list[o])}</label>' for o in options)
    hint_kind = DIFFICULTIES[get_difficulty()][0]
    hint = {"full": f'Hint: ({e(pos)}) {e(definition)}',
            "pos": f'Hint: ({e(pos)})',
            "none": ""}[hint_kind]
    hint_html = f'<p class="text-secondary">{hint}</p>' if hint else ""
    body = f"""<div class="card"><div class="card-body p-4">
    <h1 class="h4 mb-1">🧠 Quiz: fill in the blank</h1>
    <p class="small text-secondary">+{XP['quiz']} XP for each correct answer · difficulty: {e(get_difficulty())}</p>
    <p class="quote">“{blanked}”</p>
    {hint_html}
    <form method="post" action="/quiz"><input type="hidden" name="i" value="{idx}">
      <div class="list-group list-group-flush mb-3">{radios}</div>
      <button class="btn btn-primary px-4" type="submit">Check answer</button></form>
  </div></div>
  <div class="card mt-3"><div class="card-body d-flex flex-wrap align-items-center justify-content-between gap-2">
    <div><h2 class="h6 mb-1">😀 Emoji Challenge</h2>
    <p class="small text-secondary mb-0">Decode the emojis — guess the English word or expression. Easy, medium and hard levels!</p></div>
    <a class="btn btn-outline-primary" href="/quiz/emoji">Play →</a>
  </div></div>"""
    return layout(body, "Quiz", current_path="/quiz")


def render_review():
    queue = review_queue()
    stats = review_stats()
    if not queue:
        empty = "" if stats["total"] else "No words in your review list yet — miss a quiz answer or tap 🔁 Review on a word."
        body = f"""<div class="card"><div class="card-body p-4 text-center py-5">
      <div class="fs-1 mb-2">🎉</div>
      <h1 class="h4">All caught up!</h1>
      <p class="text-secondary">{empty or "Nothing is due right now. Words you struggle with will reappear here."}</p>
      <a class="btn btn-primary" href="/quiz">Take the quiz</a>
      <a class="btn btn-soft" href="/">Back to today</a>
    </div></div>"""
        return layout(body, "Review", current_path="/review")

    cards = ""
    for r in queue:
        entry = get_word_entry(r["word"])
        word, phon, pos, definition, example = entry if entry else (r["word"], "", "", "", "")
        due_label = "due today" if r["due"] == today_date().isoformat() else f"due {r['due']}"
        cards += f"""<div class="card review-card mb-3"><div class="card-body">
      <div class="d-flex flex-wrap justify-content-between align-items-start gap-2 mb-2">
        <div><span class="word-big fw-semibold">{e(word)}</span>
          <button class="speak" data-speak="{e(word)}" title="Hear the word" type="button">🔊</button>
          {f'<div class="text-secondary">{e(phon)}</div>' if phon else ""}</div>
        <span class="badge rounded-pill bg-warning-subtle text-warning-emphasis review-due-pill">{due_label} · {r['lapses']} lapse{'s' if r['lapses'] != 1 else ''}</span>
      </div>
      <div class="fst-italic text-primary">{e(pos)}</div>
      <p>{e(definition)}</p>
      <div class="example-box p-3">“{highlight(example, word) if example else ''}”</div>
      <div class="d-flex gap-2 mt-3">
        <form method="post" action="/review"><input type="hidden" name="word" value="{e(word)}">
          <input type="hidden" name="result" value="know">
          <button class="btn btn-success" type="submit">✓ I know it</button></form>
        <form method="post" action="/review"><input type="hidden" name="word" value="{e(word)}">
          <input type="hidden" name="result" value="again">
          <button class="btn btn-outline-danger" type="submit">↻ Still learning</button></form>
        {f'<a class="btn btn-soft ms-auto" href="/?i={i}">Write a sentence</a>' if i is not None else ""}
      </div></div></div>"""

    body = f"""<h1 class="h4 mb-1">🔁 Spaced-repetition review</h1>
  <p class="text-secondary">{stats['due']} word{'s' if stats['due'] != 1 else ''} due · {stats['total']} in your review list.
    Words return at growing intervals — say “I know it” to push them further out.</p>
  {cards}"""
    return layout(body, "Review", current_path="/review")


# ---------------------------------------------------------------- progress page
def activity_map(weeks=20):
    """XP earned per day, laid out as GitHub-style week columns (Mon-Sun).
    Returns (columns, first_monday)."""
    today = today_date()
    start = today - datetime.timedelta(days=weeks * 7 - 1)
    with db() as conn:
        rows = conn.execute("SELECT date(created_at) d, SUM(points) p FROM xp_log WHERE user_id = ? "
                            "AND created_at >= ? GROUP BY d", (current_uid(), start.isoformat())).fetchall()
    pts = {r["d"]: r["p"] for r in rows}
    maxp = max(pts.values(), default=1)
    cols = []
    first_monday = start - datetime.timedelta(days=start.weekday())  # Monday of the first (partial) week
    d = first_monday
    while d <= today:
        col = []
        for i in range(7):
            day = d + datetime.timedelta(days=i)
            if day > today:
                col.append("future")
            else:
                v = pts.get(day.isoformat(), 0) if day >= start else 0
                lvl = 0 if v == 0 else 1 if v <= maxp * .25 else 2 if v <= maxp * .5 else 3 if v <= maxp * .75 else 4
                col.append(f"h{lvl}")
        cols.append(col)
        d += datetime.timedelta(days=7)
    return cols, first_monday


def xp_trend(days=30):
    """Cumulative XP for each of the last `days` days, ending today."""
    with db() as conn:
        rows = conn.execute("SELECT date(created_at) d, SUM(points) p FROM xp_log WHERE user_id = ? "
                            "GROUP BY d", (current_uid(),)).fetchall()
    byday = {r["d"]: r["p"] for r in rows}
    series, total = [], 0
    d = today_date() - datetime.timedelta(days=days - 1)
    while d <= today_date():
        total += byday.get(d.isoformat(), 0)
        series.append((d, total))
        d += datetime.timedelta(days=1)
    return series


def xp_chart_svg(series):
    w, h, pad_l, pad_r, pad_t, pad_b = 640, 170, 46, 14, 14, 26
    n = len(series)
    maxv = max((v for _, v in series), default=1) or 1

    def X(i):
        return pad_l + (w - pad_l - pad_r) * i / max(1, n - 1)

    def Y(v):
        return pad_t + (h - pad_t - pad_b) * (1 - v / maxv)

    pts = " ".join(f"{X(i):.1f},{Y(v):.1f}" for i, (_, v) in enumerate(series))
    area = f"{X(0):.1f},{h - pad_b} " + pts + f" {X(n - 1):.1f},{h - pad_b}"
    labels = ""
    for i in range(0, n, max(1, n // 6)):
        labels += (f'<text x="{X(i):.1f}" y="{h - 8}" text-anchor="middle">'
                   f'{series[i][0].strftime("%b %d")}</text>')
    labels += (f'<text x="{pad_l}" y="{pad_t - 2}" text-anchor="start">{maxv} XP</text>'
               f'<text x="{pad_l}" y="{h - pad_b}" text-anchor="start">0</text>')
    return (f'<svg class="chart-box" viewBox="0 0 {w} {h}" role="img" aria-label="XP over time">'
            f'<polygon class="area" points="{area}"/>'
            f'<polyline points="{pts}"/>'
            f'<circle class="dot" cx="{X(n - 1):.1f}" cy="{Y(series[-1][1]):.1f}" r="4"/>{labels}</svg>')


def render_progress():
    s = get_stats()
    lv = level_info(s["xp"])
    cols, first_monday = activity_map()
    heat_cols = []
    today = today_date()
    for ci, col in enumerate(cols):
        monday = first_monday + datetime.timedelta(days=ci * 7)
        cells = ""
        for i, cls in enumerate(col):
            day = monday + datetime.timedelta(days=i)
            tip = f' title="{day:%a %b %d}"' if cls != "future" else ""
            cells += f'<div class="heat-cell {cls}"{tip}></div>'
        heat_cols.append(f'<div class="heat-col">{cells}</div>')
    heat = "".join(heat_cols)

    series = xp_trend(30)
    chart = xp_chart_svg(series)
    rv = review_stats()
    challenges = weekly_status()
    ch_done = sum(1 for c in challenges if c["done"])

    tiles = "".join(
        f'<div class="col-6 col-md-3"><div class="stat-tile"><strong>{v}</strong><span>{l}</span></div></div>'
        for v, l in [(s["xp"], "Total XP"), (lv["level"], f"Level · {lv['title']}"),
                     (s["streak"], "Day streak"), (f"{ch_done}/{len(challenges)}", "Challenges done")])

    body = f"""<h1 class="h4 mb-1">📈 Your progress</h1>
  <p class="text-secondary">Activity is measured in XP earned per day — sentences, quiz answers, reviews, and challenges all count.</p>
  <div class="row g-2 mb-4">{tiles}</div>

  <div class="card mb-4"><div class="card-body">
    <h2 class="h6 mb-1">Last 20 weeks of activity</h2>
    <div class="heatmap my-3">{heat}</div>
    <div class="d-flex justify-content-between align-items-center flex-wrap gap-2">
      <span class="small text-secondary">{first_monday:%b %d, %Y} → {today:%b %d, %Y}</span>
      <div class="heat-legend">Less
        <span class="heat-cell"></span><span class="heat-cell h1"></span><span class="heat-cell h2"></span>
        <span class="heat-cell h3"></span><span class="heat-cell h4"></span> More</div>
    </div>
  </div></div>

  <div class="card mb-4"><div class="card-body">
    <h2 class="h6 mb-1">XP — last 30 days</h2>
    <div class="small text-secondary mb-2">Currently at {s['xp']} XP total · {lv['to_next']} to level {lv['level'] + 1}</div>
    {chart}
  </div></div>

  <div class="row g-4">
    <div class="col-md-6"><div class="card h-100"><div class="card-body">
      <h2 class="h6 mb-2">🔁 Review queue</h2>
      <p class="mb-2">{rv['due']} due now · {rv['total']} words being tracked</p>
      <a class="btn btn-sm btn-primary" href="/review">Open review</a>
    </div></div></div>
    <div class="col-md-6"><div class="card h-100"><div class="card-body">
      <h2 class="h6 mb-2">📅 This week's challenges</h2>
      {"".join(f'<div class="challenge-row{" done" if c["done"] else ""}"><span>{"✅" if c["done"] else c["icon"]}</span>'
               f'<div class="flex-grow-1"><div class="c-name">{e(c["name"])}</div></div>'
               f'<span class="c-pct">{c["cur"]}/{c["target"]}</span></div>' for c in challenges)}
    </div></div></div>
  </div>"""
    return layout(body, "Progress", current_path="/progress")


def render_users(message="", kind="success"):
    users = list_users()
    rows = ""
    for u in users:
        badge = ' <span class="badge rounded-pill bg-primary-subtle text-primary-emphasis">admin</span>' if u["is_admin"] else ""
        delete = "" if len(users) <= 1 or u["id"] == current_uid() else (
            f'<form method="post" action="/users/delete" class="d-inline" '
            f'onsubmit="return confirm(\'Delete {e(u["name"])} and ALL their progress? This cannot be undone.\')">'
            f'<input type="hidden" name="id" value="{u["id"]}">'
            f'<button class="btn btn-sm btn-soft text-danger" type="submit">Delete</button></form>')
        rows += f"""<tr>
          <td><span class="d-inline-flex align-items-center gap-2">
            <span class="user-avatar" style="background:{e(u['color'])}">{PERSON_SVG}</span>
            <b>{e(u['name'])}</b>{badge}</span></td>
          <td class="text-center">{u['level']}</td>
          <td class="text-center">{u['xp']}</td>
          <td class="text-center">{u['sentences']}</td>
          <td><form method="post" action="/users/reset" class="d-flex gap-1">
            <input type="hidden" name="id" value="{u['id']}">
            <input class="form-control form-control-sm" style="max-width:130px" type="password"
                   name="password" placeholder="New password" minlength="{MIN_PASSWORD_LEN}" required>
            <button class="btn btn-sm btn-soft" type="submit">Reset</button></form></td>
          <td class="text-end text-nowrap">{delete}</td></tr>"""

    body = f"""<h1 class="h4 mb-1">👥 Manage users</h1>
  <p class="text-secondary">Only you can see this page. Each user logs in with their own name and password
     and sees only their own progress.</p>
  {alert(message, kind) if message else ""}
  <div class="card mb-4"><div class="card-body">
    <div class="table-responsive"><table class="table align-middle mb-0">
      <thead><tr><th>User</th><th class="text-center">Level</th><th class="text-center">XP</th>
        <th class="text-center">Sentences</th><th>Reset password</th><th class="text-end"></th></tr></thead>
      <tbody>{rows}</tbody></table></div>
  </div></div>
  <div class="card"><div class="card-body">
    <h2 class="h6 mb-2">Add a user</h2>
    <form method="post" action="/users/create" class="d-flex flex-wrap gap-2">
      <input class="form-control" style="max-width:220px" name="name" maxlength="30"
             placeholder="Name (e.g. Sam, Mum, Alex)" required>
      <input class="form-control" style="max-width:220px" type="password" name="password"
             placeholder="Password (min {MIN_PASSWORD_LEN} chars)" minlength="{MIN_PASSWORD_LEN}" required>
      <button class="btn btn-primary" type="submit">Create</button>
    </form>
    <div class="small text-secondary mt-2">New users start fresh at level 1 with 0 XP.</div>
  </div></div>"""
    return layout(body, "Manage users", current_path="/users")


def render_account(message="", kind="success"):
    me = current_user()
    admin_link = ('<a class="btn btn-soft" href="/users">👥 Manage users</a>' if me["is_admin"] else "")
    tags = ollama_tags()
    if tags is None:
        ai_status = '<span class="text-danger">⚠ Ollama not reachable — using built-in checks</span>'
        model_list = ""
    else:
        ai_status = f'<span class="text-success">✓ Ollama connected · {len(tags)} model(s) installed</span>'
        model_list = ("<div class='small text-secondary mt-1'>Installed: " +
                      e(", ".join(tags[:8])) + ("…" if len(tags) > 8 else "") + "</div>")
    ai_card = f"""<div class="card mt-4"><div class="card-body">
    <h2 class="h5">🤖 AI sentence checker</h2>
    <p class="small text-secondary">When Ollama is running, your sentences are graded by a local AI for grammar
      and correct word usage. Falls back to built-in checks if it's offline.</p>
    <div class="mb-2">{ai_status}{model_list}</div>
    <form method="post" action="/account/llm">
      <div class="form-check mb-2">
        <input class="form-check-input" type="checkbox" name="enabled" value="1" id="llmen"
               {"checked" if llm_enabled() else ""}>
        <label class="form-check-label" for="llmen">Use AI checking</label>
      </div>
      <input class="form-control mb-2" name="model" value="{e(ollama_model())}"
             placeholder="Model name (e.g. llama3.2)" maxlength="60">
      <input class="form-control mb-3" name="url" value="{e(ollama_base())}"
             placeholder="Ollama URL" maxlength="120">
      <button class="btn btn-primary" type="submit">Save AI settings</button>
    </form>
    <div class="small text-secondary mt-2">Override with env vars <code>OLLAMA_URL</code> / <code>OLLAMA_MODEL</code>.</div>
  </div></div>"""
    body = f"""<div class="row justify-content-center"><div class="col-lg-8 col-xl-6">
  <div class="card mb-4"><div class="card-body">
    <div class="d-flex align-items-center gap-3">
      <span class="user-avatar" style="background:{e(me['color'])};width:3rem;height:3rem">
        <svg viewBox="0 0 24 24" width="22" height="22" fill="currentColor" aria-hidden="true">
        <path d="M12 12a4.5 4.5 0 1 0-4.5-4.5A4.5 4.5 0 0 0 12 12zm0 1.8c-3.1 0-7.5 1.6-7.5 4.5v1.2h15v-1.2c0-2.9-4.4-4.5-7.5-4.5z"/></svg></span>
      <div><div class="fw-semibold fs-5">{e(me['name'])}</div>
        <div class="small text-secondary">Level {level_for(total_xp())} · member since {e(me['created_at'][:10])}</div></div>
    </div>
    <hr>
    <div class="d-flex flex-wrap gap-2">{admin_link}
      <form method="post" action="/logout"><button class="btn btn-outline-danger" type="submit">Log out</button></form>
    </div>
  </div></div>
  <div class="card"><div class="card-body">
    <h2 class="h5">Change password</h2>
    {alert(message, kind) if message else ""}
    <form method="post" action="/account/password">
      <input type="password" class="form-control mb-2" name="old" placeholder="Current password" required>
      <input type="password" class="form-control mb-2" name="new" placeholder="New password (min {MIN_PASSWORD_LEN} chars)"
             minlength="{MIN_PASSWORD_LEN}" required>
      <input type="password" class="form-control mb-3" name="confirm" placeholder="Confirm new password" required>
      <button class="btn btn-primary" type="submit">Update password</button>
    </form>
  </div></div>{ai_card}
</div></div>"""
    return layout(body, "Account", current_path="/account")


def render_login(error=""):
    css = asset("bootstrap.min.css", BOOTSTRAP_CSS_CDN)
    js = asset("bootstrap.bundle.min.js", BOOTSTRAP_JS_CDN)
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Log in · DailyVocab</title>
<link rel="stylesheet" href="{css}"><style>{CSS}</style></head>
<body class="d-flex align-items-center" style="min-height:100vh">
<div class="container" style="max-width:400px">
  <div class="card shadow-lg"><div class="card-body p-4 p-md-5 text-center">
    <div class="mb-2 d-flex justify-content-center">{logo_svg(64)}</div>
    <h1 class="h3 mb-1 fw-bold">DailyVocab</h1>
    <p class="text-secondary small mb-4">Log in to continue your word practice</p>
    {alert(error) if error else ""}
    <form method="post" action="/login">
      <input class="form-control mb-3" name="name" placeholder="Username" autocomplete="username" required autofocus>
      <input class="form-control mb-4" type="password" name="password" placeholder="Password"
             autocomplete="current-password" required>
      <button class="btn btn-primary w-100 py-2" type="submit">Log in</button>
    </form>
    <hr>
    <p class="small text-secondary mb-2">New here?</p>
    <a class="btn btn-soft w-100" href="/signup">Create an account</a>
  </div></div>
  <p class="text-center small text-secondary mt-3">Each user keeps their own progress, XP and badges.</p>
</div>
<script src="{js}"></script></body></html>"""


def render_signup(error=""):
    css = asset("bootstrap.min.css", BOOTSTRAP_CSS_CDN)
    js = asset("bootstrap.bundle.min.js", BOOTSTRAP_JS_CDN)
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Create account · DailyVocab</title>
<link rel="stylesheet" href="{css}"><style>{CSS}</style></head>
<body class="d-flex align-items-center" style="min-height:100vh">
<div class="container" style="max-width:400px">
  <div class="card shadow-lg"><div class="card-body p-4 p-md-5 text-center">
    <div class="mb-2 d-flex justify-content-center">{logo_svg(64)}</div>
    <h1 class="h3 mb-1 fw-bold">Create account</h1>
    <p class="text-secondary small mb-4">Start your own vocabulary journey</p>
    {alert(error) if error else ""}
    <form method="post" action="/signup">
      <input class="form-control mb-3" name="name" placeholder="Username" autocomplete="username"
             maxlength="30" required autofocus>
      <input class="form-control mb-3" type="password" name="password" placeholder="Password (min {MIN_PASSWORD_LEN} chars)"
             autocomplete="new-password" minlength="{MIN_PASSWORD_LEN}" required>
      <input class="form-control mb-4" type="password" name="confirm" placeholder="Confirm password"
             autocomplete="new-password" required>
      <button class="btn btn-primary w-100 py-2" type="submit">Create account</button>
    </form>
    <hr>
    <p class="small text-secondary mb-0">Already have an account? <a href="/login">Log in</a></p>
  </div></div>
</div>
<script src="{js}"></script></body></html>"""


def render_edit(row, error="", draft=None):
    text = row["sentence"] if draft is None else draft
    body = f"""<div class="row justify-content-center"><div class="col-lg-8 col-xl-6"><div class="card"><div class="card-body p-4">
    <h1 class="h5">Edit your sentence for “{e(row['word'])}”</h1>
    {alert(error)}
    <form method="post" action="/edit"><input type="hidden" name="id" value="{row['id']}">
      <textarea class="form-control mb-3" name="sentence" rows="4" maxlength="{MAX_LEN}" required>{e(text)}</textarea>
      <button class="btn btn-primary" type="submit">Check &amp; save</button>
      <a class="btn btn-soft" href="/">Cancel</a>
    </form></div></div></div></div>"""
    return layout(body, "Edit sentence", side=False)


# ------------------------------------------------------------------ server
WORD_INDEX = {w[0]: i for i, w in enumerate(WORDS)}


def parse_index(value):
    try:
        i = int(value)
        wi = word_index()
        return i if 0 <= i < len(wi) else 0
    except (TypeError, ValueError):
        return 0


class Handler(BaseHTTPRequestHandler):
    def send_body(self, body, status=200, ctype="text/html; charset=utf-8", extra=None):
        data = body if isinstance(body, bytes) else body.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(data)

    def redirect(self, location):
        self.send_response(303)
        self.send_header("Location", location)
        self.end_headers()

    def read_form(self):
        length = int(self.headers.get("Content-Length", 0))
        return {k: v[0] for k, v in parse_qs(self.rfile.read(length).decode("utf-8")).items()}

    def not_found(self):
        if not self.authed_uid():
            self.send_body("<h1>404 Not Found</h1>", 404, "text/plain; charset=utf-8")
            return
        self.send_body(layout("<div class='card'><div class='card-body'><h1 class='h4'>Page not found</h1>"
                              "<a href='/'>Back home</a></div></div>", side=False), 404)

    def get_row(self, raw_id):
        try:
            with db() as conn:
                return conn.execute("SELECT * FROM sentences WHERE id = ? AND user_id = ?",
                                    (int(raw_id), current_uid())).fetchone()
        except (TypeError, ValueError):
            return None

    # ---- auth
    def session_token(self):
        try:
            jar = http.cookies.SimpleCookie(self.headers.get("Cookie", ""))
            return jar["wotd_session"].value if "wotd_session" in jar else None
        except http.cookies.CookieError:
            return None

    def authed_uid(self):
        return session_uid(self.session_token())

    def require_auth(self):
        uid = self.authed_uid()
        if not uid:
            self.redirect("/login")
            return False
        CURRENT_UID.set(uid)
        CURRENT_WORD_INDEX.set(build_word_index(uid))
        return True

    def require_admin(self):
        if not self.require_auth():
            return False
        if not is_admin():
            self.not_found()
            return False
        return True

    def login_redirect(self, uid):
        token = create_session(uid)
        CURRENT_UID.set(uid)
        CURRENT_WORD_INDEX.set(build_word_index(uid))
        self.send_response(303)
        self.send_header("Location", "/")
        self.send_header("Set-Cookie",
                         f"wotd_session={token}; Path=/; HttpOnly; SameSite=Lax; Max-Age={SESSION_DAYS * 86400}")
        self.end_headers()

    def logout(self):
        destroy_session(self.session_token())
        self.send_response(303)
        self.send_header("Location", "/login")
        self.send_header("Set-Cookie", "wotd_session=; Path=/; HttpOnly; Max-Age=0")
        self.end_headers()

    # ---- GET
    def do_GET(self):
        url = urlparse(self.path)
        query = {k: v[0] for k, v in parse_qs(url.query).items()}
        if url.path == "/login":
            self.redirect("/") if self.authed_uid() else self.send_body(render_login())
            return
        if url.path == "/signup":
            self.redirect("/") if self.authed_uid() else self.send_body(render_signup())
            return
        if url.path == "/logout":
            self.logout()
            return
        if url.path.startswith("/static/"):
            name = url.path[8:]
            if name in STATIC_FILES and (STATIC_DIR / name).is_file():
                self.send_body((STATIC_DIR / name).read_bytes(), ctype=STATIC_FILES[name],
                               extra={"Cache-Control": "max-age=86400"})
                return
            self.not_found()
            return
        if not self.require_auth():
            return
        if url.path == "/account":
            self.send_body(render_account())
        elif url.path == "/users":
            self.send_body(render_users()) if is_admin() else self.not_found()
        elif url.path == "/":
            index = parse_index(query.get("i"))
            self.send_body(render_main(index, back=clean_back(self.path), banner=celebrate_from_query(query),
                                       q=query.get("q", "").strip(), fav_only=query.get("fav") == "1",
                                       warn=query.get("warn", "")))
        elif url.path == "/random":
            self.redirect(f"/?i={random.randrange(len(WORDS))}")
        elif url.path == "/words":
            self.send_body(render_words(added=query.get("added", "").strip() or None))
        elif url.path == "/quiz/emoji":
            level = query.get("level", "medium")
            self.send_body(render_emoji_game(level=level, puzzle_id=query.get("p") or None,
                                             guess=query.get("guess", "")[:60],
                                             error=query.get("error", "")[:200],
                                             hint=query.get("hint") == "1"))
        elif url.path == "/quiz":
            self.send_body(render_quiz())
        elif url.path == "/review":
            self.send_body(render_review())
        elif url.path == "/progress":
            self.send_body(render_progress())
        elif url.path == "/edit":
            row = self.get_row(query.get("id"))
            self.send_body(render_edit(row)) if row else self.not_found()
        elif url.path == "/export.csv":
            with db() as conn:
                rows = conn.execute("SELECT word, sentence, favorite, created_at FROM sentences "
                                    "WHERE user_id = ? ORDER BY id", (current_uid(),)).fetchall()
            out = io.StringIO()
            writer = csv.writer(out)
            writer.writerow(["word", "sentence", "favorite", "created_at"])
            for r in rows:
                writer.writerow([r["word"], r["sentence"], r["favorite"], r["created_at"]])
            self.send_body(out.getvalue(), ctype="text/csv; charset=utf-8",
                           extra={"Content-Disposition": 'attachment; filename="my-sentences.csv"'})
        else:
            self.not_found()

    # ---- POST
    def do_POST(self):
        form = self.read_form()
        path = self.path

        if path == "/login":
            name = form.get("name", "").strip()
            password = form.get("password", "")
            with db() as conn:
                row = conn.execute("SELECT * FROM users WHERE lower(name) = lower(?)",
                                   (name,)).fetchone() if name else None
            if row and verify_password(password, row["password_hash"]):
                self.login_redirect(row["id"])
            else:
                self.send_body(render_login("Incorrect username or password."))
            return
        if path == "/signup":
            name = form.get("name", "")
            password = form.get("password", "")
            if password != form.get("confirm", ""):
                self.send_body(render_signup("Passwords don't match."))
                return
            uid, err = create_user(name, password)
            if err:
                self.send_body(render_signup(err))
            else:
                self.login_redirect(uid)  # sign the new user straight in
            return
        if path == "/logout":
            self.logout()
            return
        if not self.require_auth():
            return

        if path == "/submit":
            index = parse_index(form.get("i"))
            words_list = list(word_index().keys())
            word = words_list[index] if index < len(words_list) else None
            if not word:
                self.redirect("/")
                return
            sentence = " ".join(form.get("sentence", "").split())  # tidy whitespace
            ok, error, warnings = check_sentence(sentence, word)
            if ok:
                r = reward_sentence(word, sentence)
                params = {"i": index, "saved": 1, "xp": r["xp"]}
                if warnings:
                    params["warn"] = " ".join(warnings)
                if r["lvl"]:
                    params["lvl"] = r["lvl"]
                if r["goal"]:
                    params["goal"] = 1
                if r["badges"]:
                    params["badges"] = ",".join(r["badges"])
                self.redirect("/?" + urlencode(params, safe=","))
            else:
                self.send_body(render_main(index, back=f"/?i={index}", error=error, draft=sentence))

        elif path == "/delete":
            row = self.get_row(form.get("id"))
            if row:
                with db() as conn:
                    conn.execute("DELETE FROM sentences WHERE id = ?", (row["id"],))
            self.redirect(safe_back(form.get("back")))

        elif path == "/fav":
            row = self.get_row(form.get("id"))
            back = safe_back(form.get("back"))
            if row:
                with db() as conn:
                    conn.execute("UPDATE sentences SET favorite = 1 - favorite WHERE id = ?", (row["id"],))
                new = award_badges()
                if new:
                    back += ("&" if "?" in back else "?") + "badges=" + ",".join(new)
            self.redirect(back)

        elif path == "/edit":
            row = self.get_row(form.get("id"))
            if not row:
                return self.not_found()
            sentence = " ".join(form.get("sentence", "").split())
            ok, error, _ = check_sentence(sentence, row["word"], exclude_id=row["id"])
            if ok:
                with db() as conn:
                    conn.execute("UPDATE sentences SET sentence = ? WHERE id = ?", (sentence, row["id"]))
                self.redirect("/")
            else:
                self.send_body(render_edit(row, error, draft=sentence))

        elif path == "/flag":
            index = parse_index(form.get("i"))
            word = list(word_index().keys())[index] if index < len(word_index()) else None
            if word:
                flag_for_review(word)
            self.redirect(safe_back(form.get("back")) or f"/?i={index}")

        elif path == "/review":
            word = form.get("word", "")
            result = form.get("result", "")
            if word in word_index() and result in ("know", "again"):
                record_review_result(word, result == "know")
            self.redirect("/review")

        elif path == "/users/create":
            if not is_admin():
                return self.not_found()
            uid, err = create_user(form.get("name", ""), form.get("password", ""))
            self.send_body(render_users(err, "danger") if err
                           else render_users(f"User “{form.get('name', '').strip()}” created."))

        elif path == "/users/reset":
            if not is_admin():
                return self.not_found()
            try:
                target = int(form.get("id", "0"))
            except (TypeError, ValueError):
                target = 0
            pw = form.get("password", "")
            if len(pw) < MIN_PASSWORD_LEN:
                self.send_body(render_users(f"Password must be at least {MIN_PASSWORD_LEN} characters.", "danger"))
            elif not set_password(target, pw):
                self.not_found()
            else:
                self.send_body(render_users("Password updated."))

        elif path == "/users/delete":
            if not is_admin():
                return self.not_found()
            try:
                err = delete_user(int(form.get("id", "0")))
            except (TypeError, ValueError):
                err = "Invalid user."
            self.send_body(render_users(err, "danger") if err else render_users("User deleted."))

        elif path == "/account/password":
            me = current_user()
            old, new, confirm = form.get("old", ""), form.get("new", ""), form.get("confirm", "")
            if not verify_password(old, me["password_hash"]):
                self.send_body(render_account("Current password is incorrect.", "danger"))
            elif new != confirm:
                self.send_body(render_account("New passwords don't match.", "danger"))
            elif len(new) < MIN_PASSWORD_LEN:
                self.send_body(render_account(f"Password must be at least {MIN_PASSWORD_LEN} characters.", "danger"))
            else:
                set_password(me["id"], new)
                self.send_body(render_account("Password updated."))

        elif path == "/account/llm":
            set_setting("llm_enabled", "1" if form.get("enabled") else "0")
            if form.get("model", "").strip():
                set_setting("llm_model", form["model"].strip()[:60])
            if form.get("url", "").strip():
                set_setting("llm_url", form["url"].strip()[:120])
            self.redirect("/account")

        elif path == "/settings":
            d = form.get("difficulty", "")
            if d in DIFFICULTIES:
                set_setting("difficulty", d)
            self.redirect(safe_back(form.get("back")))

        elif path == "/words/add":
            word = form.get("word", "").strip().lower()
            if not word or not re.match(r"^[a-z'-]+$", word):
                self.send_body(render_words_error("Enter a valid English word (letters only)."))
                return
            if word in word_index():
                self.send_body(render_words_error("You already have this word."))
                return
            if form.get("manual") == "1":
                # no-AI fallback: the user fills in the metadata themselves
                phonetic = form.get("phonetic", "").strip()[:60]
                pos = " ".join(form.get("pos", "").split())[:40] or "word"
                definition = " ".join(form.get("definition", "").split())[:300] or "A word you're learning."
                example = " ".join(form.get("example", "").split())[:MAX_LEN]
                if not example:
                    example = f"She wanted to learn the word {word}."
                success, err = add_custom_word(word, phonetic, pos, definition, example)
                if success:
                    CURRENT_WORD_INDEX.set(build_word_index())
                    self.redirect("/words?added=" + quote(word))
                else:
                    self.send_body(render_words_error(err or "Failed to add word."))
                return
            valid, entry, correction, ai_err = llm_validate_word(word)
            if valid and entry:
                success, err = add_custom_word(*entry)
                if success:
                    CURRENT_WORD_INDEX.set(build_word_index())
                    self.redirect("/words?added=" + quote(word))
                else:
                    self.send_body(render_words_error(err or "Failed to add word."))
            elif correction:
                self.send_body(render_words_error(f"\"{word}\" doesn't look like a valid word. Did you mean \"{correction}\"?"))
            elif ai_err == "offline":
                self.send_body(render_words_error("Can't reach Ollama — is it running? You can still add the word manually below."))
            elif ai_err == "disabled":
                self.send_body(render_words_error("AI checking is turned off — enable it on your account page, or add the word manually below."))
            else:
                self.send_body(render_words_error("The AI couldn't validate this word — try again, or add it manually below."))

        elif path == "/quiz":
            idx = parse_index(form.get("i"))
            choice = form.get("choice", "")
            wi = word_index()
            if choice not in wi:
                return self.redirect("/quiz")
            words_list = list(wi.keys())
            correct = choice == words_list[idx]
            quiz_word = words_list[idx]
            xp_before = total_xp()
            with db() as conn:
                conn.execute("INSERT INTO quiz_results (user_id, word, correct, created_at) VALUES (?, ?, ?, ?)",
                             (current_uid(), quiz_word, int(correct), now_str()))
                if correct:
                    add_xp(conn, "quiz", note=quiz_word)
                    has_review = conn.execute("SELECT 1 FROM reviews WHERE user_id = ? AND word = ?",
                                              (current_uid(), quiz_word)).fetchone() is not None
                else:
                    has_review = True  # a wrong answer always puts the word in review
            # feed the spaced-repetition queue: a wrong answer always lapses the word;
            # a correct answer only counts if the word is already being tracked
            if not correct or has_review:
                record_review_result(quiz_word, correct)
            reward = finish_reward(xp_before)
            self.send_body(render_quiz({"idx": idx, "choice": choice, "correct": correct, "reward": reward}))

        elif path == "/quiz/emoji":
            pid = form.get("p", "")[:10]
            level = form.get("level", "medium")
            guess = " ".join(form.get("guess", "").split())[:60]
            puzzle = find_emoji_puzzle(pid)
            if puzzle is None or puzzle["level"] != level:
                self.send_body(render_emoji_game(level=level,
                                                 error="That puzzle expired — here's a fresh one!"))
                return
            if not guess:
                self.send_body(render_emoji_game(level=level, puzzle_id=pid, error="Type your guess first!"))
                return
            correct = emoji_puzzle_correct(guess, puzzle)
            xp_before = total_xp()
            with db() as conn:
                conn.execute("INSERT INTO quiz_results (user_id, word, correct, created_at) VALUES (?, ?, ?, ?)",
                             (current_uid(), puzzle["answers"][0], int(correct), now_str()))
                if correct:
                    add_xp(conn, EMOJI_LEVELS[puzzle["level"]][2], note=puzzle["answers"][0][:80])
            reward = finish_reward(xp_before)
            self.send_body(render_emoji_game(result={"puzzle": puzzle, "correct": correct,
                                                     "guess": guess, "reward": reward}))

        else:
            self.not_found()

    def log_message(self, fmt, *args):  # quieter console
        print(f"{self.address_string()} - {fmt % args}")


if __name__ == "__main__":
    # sanity checks for anyone who adds words: the example must contain the word, and words must be unique
    for w in WORDS:
        assert contains_word(w[4], w[0]), f"Example for '{w[0]}' must contain the word itself"
    assert len(WORD_INDEX) == len(WORDS), "Duplicate word in WORDS"
    init_db()
    award_badges()  # quietly unlock badges for anything you already achieved
    threading.Thread(target=warm_llm, daemon=True).start()  # preload the AI model
    print(f"DailyVocab running at http://{HOST}:{PORT}  (Ctrl+C to stop)")
    ThreadingHTTPServer((HOST, PORT), Handler).serve_forever()