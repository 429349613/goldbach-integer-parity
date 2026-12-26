"""Run the three self-contained finite verifiers, on Python 3.12 or newer."""
from pathlib import Path
from runpy import run_path


def main():
    if not __debug__:
        raise RuntimeError("The finite verifiers require assertions")
    here = Path(__file__).resolve().parent
    for name in ("cube.py", "boxes.py", "private.py"):
        print(f"Checking {name}", flush=True)
        run_path(str(here / name), run_name="__main__")
    print("PASS: signed-divisor certificates, bounded weights and private witnesses")


if __name__ == "__main__":
    main()
