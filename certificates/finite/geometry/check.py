"""Offline finite certificate checks. Run with Python -I -B -X utf8."""
from pathlib import Path
import runpy
import sys


def main():
    if sys.flags.optimize:
        raise RuntimeError("Run without -O to keep the mathematical assertions active.")
    folder = Path(__file__).resolve().parent
    for module in ('jam', 'spectral', 'limits', 'sieve', 'grid'):
        print(f'[{module}]', flush=True)
        functions = runpy.run_path(str(folder / (module + '.py')))
        functions['check']()
    print("PASS: SV-75/76/81 finite certificates. No unconditional prime estimate follows.")


if __name__ == '__main__':
    main()
