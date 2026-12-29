"""Offline entry point for ordinary rows on the full reflected prime support."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    for module in ("geometry.py", "eighth.py", "triangles.py", "small_two.py",
                   "idempotent.py", "joint.py", "sixth.py", "profile.py",
                   "five.py", "capacity.py"):
        runpy.run_path(str(HERE / module))["check"]()


if __name__ == "__main__":
    check()
