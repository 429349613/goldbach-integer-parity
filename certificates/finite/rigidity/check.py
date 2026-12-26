"""Run the self-contained, standard-library finite checks for IP-34/35/38."""
from pathlib import Path
import runpy


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for script in ("boundaries", "newman", "staircase", "ip19"):
        print(f"== {script} ==")
        runpy.run_path(str(Path(__file__).with_name(script+".py").resolve()), run_name="__main__")
    print("Finite rigidity checks passed.")


if __name__ == "__main__":
    main()
