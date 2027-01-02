"""Portable, offline integrity, hygiene audit, and reproduction checks."""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime
from pathlib import Path
import re
import subprocess
import sys

if sys.flags.isolated or getattr(sys.flags, "safe_path", False):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from research import ROOT, is_link, read_ledger, renames
from desk import load_tasks
from tools.archive_rules import valid_login

SKILL = ".agents/skills/integer-goldbach-parity"
AREAS = ("notes", "obstructions", "references", "studies", "certificates", "tools", "tests",
         "ledger", "lean", SKILL)
LOG_LINE_WARN_BYTES = 600
SLOW_TIMEOUTS = {
    "certificates/finite/ideas": 360,
    "certificates/finite/ip40": 300,
    "certificates/finite/sv85": 360,
    "certificates/finite/shift": 300,
    "studies/20261226-429349613-带号除数与有限观测证书": 360,
    "studies/20261225-nap-六标记陈氏上筛与超2H里程碑": 900,
    "studies/20261225-nap-任意移位8比13与19301比31111及SP33零KS431比31668": 600,
    "studies/20261225-nap-六标记陈氏8比13认证与中心1U突破": 600,
    "studies/20261225-nap-已证GRH变分常数双向夹逼与CFZ套叠及Volterra": 360,
    "studies/20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集": 600,
}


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


def check_name(stem):
    """Allow hyphenated author handles. The last hyphen starts the topic."""
    stamp, _, rest = stem.partition("-")
    author, _, topic = rest.rpartition("-")
    if not (re.fullmatch(r"[0-9]{8}", stamp)
            and valid_login(author)
            and re.fullmatch(r"[A-Za-z0-9α-ωΑ-Ω一-鿿]{1,40}", topic)
            and re.search(r"[一-鿿]", topic)):
        raise ValueError(f"请按 YYYYMMDD-署名-中文主题 命名 {stem}")
    datetime.strptime(stamp, "%Y%m%d")


def check_archive(paths):
    names = set()
    for name in paths:
        parts = name.split("/")
        if len(parts) < 2 or parts[0] not in ("notes", "obstructions", "studies", "references"):
            continue
        if parts[0] == "studies" and len(parts) > 2:
            names.add(parts[1])
        if parts[-1] != "README.md" and parts[-1].endswith(".md"):
            names.add(parts[-1][:-3])
    for stem in sorted(names):
        check_name(stem)
    for old, target in renames().items():
        if old in paths or target not in paths:
            raise ValueError(f"路径迁移未完成 {old} -> {target}")


def integrity():
    _, records = read_ledger()
    tasks = load_tasks()
    sources = list(ROOT.glob("*.md")) + list(ROOT.glob("*.py"))
    for area in AREAS:
        sources.extend(files(ROOT / area))
    paths = {p.relative_to(ROOT).as_posix() for p in sources}
    paths.update(parent.as_posix() for p in sources for parent in p.relative_to(ROOT).parents)
    check_archive(paths)
    docs = programs = 0
    for path in sources:
        if path.suffix == ".py":
            compile(path.read_bytes(), str(path), "exec")
            programs += 1
        if path.suffix != ".md":
            continue
        if br"\operatorname" in path.read_bytes():
            raise ValueError(f"Markdown 数学算子请用直立体或标准命令 {path}")
        docs += 1
    print(f"Checked {len(records)} records, {len(tasks)} public task mappings, {docs} Markdown files, "
          f"{programs} Python sources.", flush=True)
    run(".", SKILL + "/scripts/check_links.py", ".")


def run(folder, *args, timeout=180):
    print("Checking", folder, *args, flush=True)
    subprocess.run([sys.executable, "-E", "-S", "-B", "-X", "utf8", *args],
                   cwd=ROOT / folder, check=True, timeout=timeout)


def discovered_checks(root):
    """Only designated, argument-free checks in the public research tree."""
    for pattern in ("studies/*/verify.py", "tools/spectral/check_*.py", "tools/models/check_*.py"):
        for script in sorted(root.glob(pattern)):
            if script.parent.name.startswith("."):
                continue
            if is_link(script.parent) or is_link(script) or not script.is_file():
                raise ValueError(f"not an ordinary check: {script}")
            yield script.parent.relative_to(root).as_posix(), script.name


def finite_checks(root):
    """A public certificate package opts in with one offline check.py."""
    base = root / "certificates" / "finite"
    for component in (base.parent, base):
        if component.is_symlink() or (component.exists() and is_link(component)):
            raise ValueError(f"unexpected link in certificate tree: {component}")
        if not component.is_dir():
            return
    for folder in sorted(base.iterdir()):
        if folder.name.startswith("."):
            continue
        if is_link(folder):
            raise ValueError(f"unexpected link in certificate tree: {folder}")
        if not folder.is_dir():
            continue
        script = folder / "check.py"
        if script.is_symlink() or (script.exists() and (is_link(script) or not script.is_file())):
            raise ValueError(f"not an ordinary check: {script}")
        if script.is_file():
            yield folder.relative_to(root).as_posix(), script.name


# Small entries also run in plain integrity mode and --fast. They must be
# discoverable by reproduce_studies(), which runs them in the full modes.
DEFAULT_STUDY_CHECKS = (
    ("tools/spectral", "check_ip54_boundaries.py"),
)
EXTRA_FAST_CHECKS = (
    ("tools/models", "verify_lagrangian_frey_selmer.py"),
    ("tools/models", "test_boolean_diagnostic.py"),
)
EXTRA_STUDY_CHECKS = (
    ("studies/20261212-429349613-固定和的反射约束与平衡卷积", "arc_control.py"),
    ("studies/20261212-429349613-粗糙集合的熵与标签互补", "replay_swaps.py"),
    ("studies/20261225-429349613-CaseC2推至13比8与零GL2超临界5比9自旋及混合MR", "checks.py"),
    ("studies/20261225-429349613-无条件亚哥德巴赫L2压缩与倍数桥头堡及布尔GRH坍塌", "checks.py"),
    ("tools", "forum_checks.py"),
    ("tools", "full_signed_cutoffs.py"),
    ("tools", "log_cofactor_check.py"),
    ("tools", "midpoint_receipt.py"),
    ("tools", "signed_divisor_pairs.py"),
    ("tools/reflection", "reflected_divisor_block_check.py"),
    ("tools/replacement", "wheel_bounds.py"),  # default rational audit only
    ("tools/t0113_integer", "countermodels.py"),
    ("tools/t0113_integer", "four_actual.py"),
    ("tools/t0113_integer", "replay.py"),
)


def audit():
    """Read-only collaboration hygiene summary (non-fatal advisory report)."""
    from tools import ideas_index
    _, records = read_ledger()
    ledger_refs = {ref for row in records.values() for ref in row["refs"]}
    study_dirs = sorted(p.name for p in (ROOT / "studies").iterdir() if p.is_dir() and not p.name.startswith("."))
    unindexed = [sd for sd in study_dirs if not any(ref.startswith(f"studies/{sd}/") for ref in ledger_refs)]

    active, archived = ideas_index.scan()
    open_by_author = Counter(r["author"] for r in active if r["status"] == "open")
    wip_over = [(a, c) for a, c in sorted(open_by_author.items()) if c > ideas_index.WIP_SOFT_LIMIT]

    # Cross-check open ideas against obstruction cards (detect stale open ideas)
    obs_docs = {
        p.name: p.read_text(encoding="utf-8-sig")
        for p in sorted((ROOT / "obstructions").glob("*.md"))
        if p.name != "README.md" and p.is_file() and not is_link(p)
    }
    stale_open = []
    for r in active:
        if r["status"] != "open":
            continue
        gid = r["gid"]
        name = r["name"]
        cited_by = [oname for oname, txt in obs_docs.items() if (gid and gid in txt) or (name in txt)]
        if cited_by:
            stale_open.append((r["path"], cited_by))

    # Measure ledger-referenced Python script reproduction coverage
    auto_scripts = {f"{folder}/{script}" for folder, script in discovered_checks(ROOT)}
    auto_scripts.update(f"{folder}/{script}" for folder, script in finite_checks(ROOT))
    auto_scripts.update(f"{folder}/{script}" for folder, script in (*EXTRA_FAST_CHECKS, *EXTRA_STUDY_CHECKS))
    ledger_py = {ref for ref in ledger_refs if ref.endswith(".py")}

    long_log_lines = []
    log_path = ROOT / "RESEARCH_LOG.md"
    if log_path.is_file():
        for lineno, line in enumerate(log_path.read_text(encoding="utf-8-sig").splitlines(), 1):
            nbytes = len(line.encode("utf-8"))
            if nbytes > LOG_LINE_WARN_BYTES:
                long_log_lines.append((lineno, nbytes))

    print("\n=== Collaboration Hygiene Audit ===", flush=True)
    print(f"Studies total: {len(study_dirs)}, unindexed in ledger/records.jsonl: {len(unindexed)}", flush=True)
    for sd in unindexed:
        print(f"  [unindexed study] studies/{sd}", flush=True)
    print(f"Ideas active: {len(active)}, archived: {ideas_index.archived_idea_count(archived)}", flush=True)
    print(f"Open ideas by author: {dict(sorted(open_by_author.items()))}", flush=True)
    for author, count in wip_over:
        print(f"  [WIP advisory] {author}: {count} open ideas (soft limit {ideas_index.WIP_SOFT_LIMIT})", flush=True)
    print(f"Open ideas cited in obstructions/: {len(stale_open)}", flush=True)
    for ipath, cited in stale_open:
        print(f"  [stale open idea] {ipath} <- {', '.join(cited)}", flush=True)
    print(f"Ledger .py reproduction coverage: {len(ledger_py & auto_scripts)}/{len(ledger_py)} "
          "direct entries in --reproduce", flush=True)
    for ref in sorted(ledger_py - auto_scripts):
        print(f"  [no direct entry] {ref}", flush=True)
    print(f"RESEARCH_LOG.md lines > {LOG_LINE_WARN_BYTES} bytes: {len(long_log_lines)}", flush=True)
    for lineno, nbytes in long_log_lines:
        print(f"  [long log line] RESEARCH_LOG.md:{lineno} ({nbytes} bytes)", flush=True)
    run("tools", "increment.py", "plan")


def reproduce_fast():
    run(".", "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py")
    run(".", "theory.py", "check")
    run("certificates", "-m", "unittest", "discover")
    for folder, script in EXTRA_FAST_CHECKS:
        run(folder, script)
    reproduce_finite()


def reproduce_finite():
    for folder, script in finite_checks(ROOT):
        run(folder, script, timeout=SLOW_TIMEOUTS.get(folder, 180))


def reproduce_studies():
    for folder, script in discovered_checks(ROOT):
        run(folder, script, timeout=SLOW_TIMEOUTS.get(folder, 180))
    for folder, script in EXTRA_STUDY_CHECKS:
        run(folder, script)


def reproduce():
    reproduce_fast()
    reproduce_studies()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reproduce", action="store_true", help="also run all unit tests, certificates, and study reproductions")
    parser.add_argument("--fast", action="store_true", help="run integrity plus unit tests, theory check, and finite certificates")
    parser.add_argument("--finite-only", action="store_true", help="run the standard-library certificates in certificates/finite")
    parser.add_argument("--studies-only", action="store_true", help="run only study and spectral reproductions (for parallel CI jobs)")
    parser.add_argument("--audit", action="store_true", help="print read-only collaboration hygiene summary")
    options = parser.parse_args()
    if options.finite_only and any((options.studies_only, options.reproduce, options.fast, options.audit)):
        parser.error("--finite-only runs on its own")
    if options.finite_only:
        reproduce_finite()
    elif options.studies_only:
        reproduce_studies()
    else:
        integrity()
        run("tools", "ideas_index.py", "check")
        run("tools", "daily.py", "check")
        run("tools", "increment.py", "check")
        if not options.reproduce:
            for folder, script in DEFAULT_STUDY_CHECKS:
                run(folder, script)
        if options.audit:
            audit()
        if options.reproduce:
            reproduce()
        elif options.fast:
            reproduce_fast()
    print("Checks passed.")
