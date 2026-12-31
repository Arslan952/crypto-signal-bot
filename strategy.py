"""The signal settings that may be changed automatically, with safe limits."""

import json
import os

STRATEGY_FILE = os.environ.get(
    "STRATEGY_FILE", os.path.join(os.path.dirname(os.path.abspath(__file__)), "strategy.json"))

# name: (lowest, highest, size of one change)
LIMITS = {
    "MIN_SCORE": (5, 9, 1),
    "MIN_SCORE_GAP": (1, 4, 1),
    "LONG_EXTRA_SCORE": (0, 3, 1),
    "SHORT_EXTRA_SCORE": (0, 3, 1),
    "TP1_R": (1.0, 2.5, 0.25),
    "TP2_R": (2.0, 5.0, 0.5),
    "MIN_STOP_PCT": (0.004, 0.015, 0.001),
    "MAX_STOP_PCT": (0.02, 0.06, 0.005),
    "MAX_EXTENDED_1H": (4.0, 12.0, 1.0),
    "BTC_BLOCK_1H": (0.5, 3.0, 0.25),
    "COOLDOWN_MIN": (30, 360, 30),
}


def is_valid(name, value):
    if name not in LIMITS or isinstance(value, bool) or not isinstance(value, (int, float)):
        return False
    low, high, step = LIMITS[name]
    if isinstance(step, int) and value != int(value):
        return False
    return low <= value <= high


def load_strategy(path=STRATEGY_FILE):
    """Read the settings file. A missing or bad file never stops the bot."""
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        good = {name: value for name, value in data.items() if is_valid(name, value)}
    except Exception as e:
        print("strategy file not used:", str(e)[:100])
        return {}
    for name in data:
        if name not in good:
            print(f"strategy setting ignored: {name}={data[name]!r}")
    return good
