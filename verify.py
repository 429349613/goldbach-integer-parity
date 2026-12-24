"""Portable, offline integrity and reproduction checks for this research collection."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

from research import ROOT, is_link, read_ledger
from desk import load_tasks

LINK = re.compile(r"!?\[([^\]\n]+)\]\((?:<([^>\n]+)>|((?:[^()\n]|\([^()\n]*\))*))\)")
AREAS = ("notes", "obstructions", "references", "studies", "certificates", "tools", "tests", "ledger", "lean", ".agents", "team")
STUDIES = (
    "centered-loss",
    "reciprocal-moment", "double-mark", "whole-window",
    "halfmark", "abel-windows", "balanced-convolution", "balanced-windows", "bohr-set",
    "composite-cover", "finite-replacements", "reflection-coupling",
    "rough-entropy", "selberg-rigidity", "sparse-exceptions",
)


def files(folder):
    if is_link(folder):
        raise ValueError(f"unexpected link: {folder}")
    for path in folder.iterdir():
        if path.name in {".lake", ".cache", "__pycache__", ".venv", ".git"}:
            continue
        if is_link(path):
            raise ValueError(f"unexpected link: {path}")
        if path.is_dir():
            yield from files(path)
        else:
            yield path


def integrity():
    _, records = read_ledger()
    tasks = load_tasks()
    sources = list(ROOT.glob("*.md")) + list(ROOT.glob("*.py"))
    for area in AREAS:
        sources.extend(files(ROOT / area))
    paths = {p.relative_to(ROOT).as_posix() for p in sources}
    paths.update(parent.as_posix() for p in sources for parent in p.relative_to(ROOT).parents)
    docs = links = programs = 0
    for path in sources:
        if path.suffix == ".py":
            compile(path.read_bytes(), str(path), "exec")
            programs += 1
        if path.suffix != ".md":
            continue
        docs += 1
        text = path.read_text(encoding="utf-8")
        if len(re.findall(r"^\s*```", text, re.M)) % 2:
            raise ValueError(f"unbalanced code fence in {path}")
        for match in LINK.finditer(text):
            target = (match[2] or match[3]).strip().split("#", 1)[0]
            if not target or target.startswith(("https://", "http://")):
                continue
            full = Path(os.path.normpath(path.parent / unquote(target)))
            if not full.is_relative_to(ROOT) or full.relative_to(ROOT).as_posix() not in paths:
                raise ValueError(f"broken link: {path.relative_to(ROOT)} -> {target}")
            links += 1
    print(f"Checked {len(records)} records, {len(tasks)} public task mappings, {docs} Markdown files, "
          f"{links} local links, {programs} Python sources.", flush=True)


def run(folder, *args):
    print("Checking", folder, *args, flush=True)
    subprocess.run([sys.executable, "-E", "-S", "-B", "-X", "utf8", *args],
                   cwd=ROOT / folder, check=True, timeout=180)


def reproduce():
    run(".", "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py")
    run(".", "theory.py", "check")
    run("certificates", "-m", "unittest", "discover")
    for study in STUDIES:
        run("studies/" + study, "verify.py")
    run("tools/spectral", "check_parity_scout.py")
    run("studies/balanced-convolution", "arc_control.py")
    run("studies/rough-entropy", "replay_swaps.py")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reproduce", action="store_true", help="also run the standard-library checks")
    options = parser.parse_args()
    integrity()
    run(".", "team.py", "check")
    run("tools", "daily.py", "check")
    run("tools", "increment.py", "check")
    if options.reproduce:
        reproduce()
    print("Checks passed.")
