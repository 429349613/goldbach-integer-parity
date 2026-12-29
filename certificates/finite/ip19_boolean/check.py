"""Run the offline tests of the Boolean source construction."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    for module in (
        "orientation.py", "source.py", "parity.py", "odd.py", "splice.py",
        "projection.py", "primitive.py", "block_sieve.py", "balance.py", "chains.py",
        "primitive_splice.py", "reflected.py", "prefix.py", "arcs.py", "equality.py", "pentad.py",
        "grid21.py", "products.py",
    ):
        runpy.run_path(str(HERE / module))["check"]()


if __name__ == "__main__":
    check()
