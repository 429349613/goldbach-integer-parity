"""Run the offline checks for integer multiplicative coverage."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    for module in (
        "reflection.py", "moments.py", "mass.py", "events.py", "reciprocal.py",
        "factor_edges.py", "twelve.py", "pair_mass.py", "single.py", "ranking.py",
        "small_parts.py", "common_power.py", "anchor_curve.py", "odd_cover.py",
        "suffix.py", "switch.py", "sidon.py", "exchanges.py",
    ):
        runpy.run_path(str(HERE / module))["check"]()


if __name__ == "__main__":
    check()
