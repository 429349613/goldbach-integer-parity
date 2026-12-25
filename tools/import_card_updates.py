"""Extract candidate references/updates JSON drafts from a top-level references/*.md card."""
from __future__ import annotations

import argparse
from datetime import date, datetime, timedelta, timezone
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if __package__:
    from . import daily
    from .archive_rules import ordinary_path, valid_login
else:
    sys.path.insert(0, str(ROOT / "tools"))
    import daily
    from archive_rules import ordinary_path, valid_login


def today_cst() -> str:
    return datetime.now(timezone(timedelta(hours=8))).date().isoformat()


def _patterns(day_str: str):
    return (
        ("arxiv", re.compile(r"\barXiv:((?:\d{4}\.\d{4,5}|[a-z.-]+/\d{7}))v([1-9]\d*)\b", re.I),
         lambda m: (f"arxiv:{m.group(1).lower()}@v{m.group(2)}",
                    f"https://arxiv.org/abs/{m.group(1).lower()}v{m.group(2)}")),
        ("arxiv", re.compile(r"https?://arxiv\.org/(?:abs|pdf)/((?:\d{4}\.\d{4,5}|[a-z.-]+/\d{7}))v([1-9]\d*)(?:\.pdf)?", re.I),
         lambda m: (f"arxiv:{m.group(1).lower()}@v{m.group(2)}",
                    f"https://arxiv.org/abs/{m.group(1).lower()}v{m.group(2)}")),
        ("hexagon", re.compile(r"\bhexagon:(\d{4}\.\d{4,5})v([1-9]\d*)\b", re.I),
         lambda m: (f"hexagon:{m.group(1)}@v{m.group(2)}",
                    f"https://hexagonmath.org/{m.group(1)}v{m.group(2)}")),
        ("hexagon", re.compile(r"https?://hexagonmath\.org/(?:abs/|pdf/)?(\d{4}\.\d{4,5})v([1-9]\d*)", re.I),
         lambda m: (f"hexagon:{m.group(1)}@v{m.group(2)}",
                    f"https://hexagonmath.org/{m.group(1)}v{m.group(2)}")),
        ("zenodo", re.compile(r"\bzenodo:(\d+)\b", re.I),
         lambda m: (f"zenodo:{m.group(1)}@record", f"https://zenodo.org/records/{m.group(1)}")),
        ("zenodo", re.compile(r"https?://zenodo\.org/(?:api/)?records/(\d+)", re.I),
         lambda m: (f"zenodo:{m.group(1)}@record", f"https://zenodo.org/records/{m.group(1)}")),
        ("desk", re.compile(r"https?://(?:www\.)?goldbach\.tech/api/v1/tasks/(L-[a-z0-9-]+)", re.I),
         lambda m: (f"desk:{m.group(1).lower()}@{day_str}",
                    f"https://www.goldbach.tech/api/v1/tasks/{m.group(1)}")),
        ("forum", re.compile(r"https?://github\.com/CGandGameEngineLearner/goldbach-proofs/discussions/(\d+)#discussioncomment-(\d+)", re.I),
         lambda m: (f"forum:{m.group(1)}@{m.group(2)}",
                    f"https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/{m.group(1)}#discussioncomment-{m.group(2)}")),
        ("forum", re.compile(r"https?://github\.com/CGandGameEngineLearner/goldbach-proofs/discussions/(\d+)(?!#discussioncomment-)\b", re.I),
         lambda m: (f"forum:{m.group(1)}@{day_str}",
                    f"https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/{m.group(1)}")),
        ("github", re.compile(r"https?://github\.com/([a-z0-9._-]+/[a-z0-9._-]+)/(?:commit|blob|tree)/([0-9a-f]{7,40})", re.I),
         lambda m: (f"github:{m.group(1).lower()}@{m.group(2).lower()}",
                    f"https://github.com/{m.group(1)}/commit/{m.group(2)}")),
    )


def extract_keys(text: str, day_str: str | None = None):
    """Return {source_key: url} for every versioned six-site reference found in *text*."""
    day_val = day_str or today_cst()
    found = {}
    for _, pat, builder in _patterns(day_val):
        for m in pat.finditer(text):
            key, url = builder(m)
            found.setdefault(key, url)
    return found


def extract_keys_with_context(text: str, day_str: str | None = None):
    """Return {source_key: (url, lineno, line_preview)} so reviewers can drop non-target mentions."""
    day_val = day_str or today_cst()
    pats = _patterns(day_val)
    found = {}
    for lineno, line in enumerate(text.splitlines(), 1):
        for _, pat, builder in pats:
            for m in pat.finditer(line):
                key, url = builder(m)
                if key not in found:
                    preview = " ".join(line.strip().split())[:140]
                    found[key] = (url, lineno, preview)
    return found


def drafts_for_card(card_path: Path, who: str, day_str: str):
    if not ordinary_path(card_path, ROOT) or not card_path.is_file():
        raise ValueError(f"文献卡不存在或含链接：{card_path}")
    resolved = card_path.resolve()
    rel_card = resolved.relative_to(ROOT.resolve()).as_posix()
    if not re.fullmatch(r"references/[^/\\:]+\.md", rel_card):
        raise ValueError(f"仅支持 references/ 一级目录下的 Markdown 文献卡：{rel_card}")
    if not valid_login(who):
        raise ValueError(f"署名须为合法 GitHub 登录名：{who!r}")
    date.fromisoformat(day_str)

    text = resolved.read_text(encoding="utf-8-sig")
    candidates = extract_keys_with_context(text, day_str)
    _, _, existing, _ = daily.load()

    skipped = []
    drafts = []
    contexts = {}
    for key, (url, lineno, preview) in sorted(candidates.items()):
        if key in existing:
            skipped.append(key)
            continue
        contexts[key] = f"L{lineno}: {preview}"
        drafts.append({
            "date": day_str,
            "who": who,
            "id": key,
            "url": url,
            "aliases": {},
            "title": "TODO: 原文标题",
            "authors": "TODO: 原作者",
            "published": None,
            "depth": "statement",
            "card": rel_card,
            "scope": "TODO: 假设、量词与核查边界",
            "delta": "TODO: 与既有输入的差异或失效位置",
            "impact": {"general": "TODO: 复用接口或排除范围"},
            "event": "entry",
            "previous": None,
        })
    return drafts, skipped, contexts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("card", help="references/ 一级目录下的 Markdown 文献卡路径")
    parser.add_argument("--who", required=True, help="录入者 GitHub 登录名（必填）")
    parser.add_argument("--date", default=today_cst(), help="收录日期 YYYY-MM-DD（默认北京时间今日）")
    parser.add_argument("--json", action="store_true", help="输出待补全 JSON 数组")
    args = parser.parse_args()

    try:
        card = Path(args.card)
        if not card.is_absolute():
            card = ROOT / card
        drafts, skipped, contexts = drafts_for_card(card, args.who, args.date)
        if args.json:
            print(json.dumps({"drafts": drafts, "skipped": skipped, "contexts": contexts}, ensure_ascii=False, indent=2))
        else:
            print(f"扫描完成：候选待审核 {len(drafts)} 条，已收录跳过 {len(skipped)} 条。")
            if skipped:
                print("已跳过：", ", ".join(skipped))
            for row in drafts:
                print(f"\n--- 候选草稿 {row['id']}（来源上下文 {contexts[row['id']]}）---")
                print("请先核实是否属于有效目标文献并替换全部 TODO，再传给 python -I -B tools/daily.py add -")
                print(json.dumps(row, ensure_ascii=False, indent=2))
    except (OSError, ValueError) as exc:
        print(f"提取失败：{exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    sys.exit(main())
