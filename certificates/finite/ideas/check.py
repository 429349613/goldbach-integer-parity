"""Recheck the finite limitations and two counterexamples without an optimizer."""
from pathlib import Path
import subprocess
import sys

CHECKS = ("stars", "colors", "reflection", "least_factor", "slope",
          "nonbacktracking", "sdp")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    folder = Path(__file__).resolve().parent
    for name in CHECKS:
        print(f"Checking {name}", flush=True)
        subprocess.run([sys.executable, "-I", "-S", "-B", "-X", "utf8", folder / f"{name}.py"],
                       cwd=folder, check=True)
    print(f"PASS {len(CHECKS)} finite checks")
