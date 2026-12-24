"""Public collaboration board. One mathematical gap per card, one work branch per claim."""
from __future__ import annotations

import argparse
from datetime import date, datetime, timedelta, timezone
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import unicodedata
import uuid

ROOT = Path(__file__).resolve().parent
CARDS = "team/gaps"
GAP = re.compile(r"g-[a-z0-9]+(?:-[a-z0-9]+)*")
OWNER = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")
FIXED = ("id", "title", "target", "baseline", "test", "stop")
TEXT = ("owner", "approach", "progress", "next", "updated")
ACTIVE = ("active", "blocked", "review")
STATES = ("open", *ACTIVE, "parked", "closed")
LIMIT = 32768


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


def gap_id(key):
    need(isinstance(key, str) and len(key) <= 80 and GAP.fullmatch(key), "缺口编号格式应为 g-小写短名")
    return key


def ordinary(path):
    return not (path.is_symlink() or getattr(path.lstat(), "st_file_attributes", 0)
                & stat.FILE_ATTRIBUTE_REPARSE_POINT)


def inside(path):
    need(path and "\\" not in path and ":" not in path and all(
        part and not part.startswith(".") for part in path.split("/")
    ), "只用主仓内公开证据的相对路径")
    p = ROOT
    for part in path.split("/"):
        p = p / part
        need(ordinary(p), f"不接受链接或重解析点 {path}")
    return p


def pairs(items):
    d = dict(items)
    need(len(d) == len(items), "JSON 中有重复键")
    return d


def check_text(val, label):
    need(isinstance(val, str) and len(val) <= 1200 and val == val.strip()
         and not any(unicodedata.category(c) in ("Cc", "Cf", "Cs") for c in val),
         f"{label} 应是去掉首尾空格的单行文本，最多 1200 字")


def validate(c, key):
    need(isinstance(c, dict), f"{key} 须为 JSON 对象")
    fields = {*FIXED, *TEXT, "records", "evidence", "status"}
    need(fields <= c.keys() <= fields | {"claim_id", "generation"}, f"{key} 字段不全或有未知字段")
    need(type(c.get("generation", 0)) is int and c.get("generation", 0) >= 0, "重开代次无效")
    need(c["id"] == gap_id(key), f"{key} 卡片编号与文件名不匹配")
    for field in FIXED + TEXT:
        check_text(c[field], field)
    need(all(c[k] for k in FIXED) and c["status"] in STATES, f"{key} 缺少目标或状态无效")
    for field in ("evidence", "records"):
        seq = c[field]
        need(isinstance(seq, list) and all(isinstance(a, str) and a for a in seq)
             and len(seq) == len(set(seq)), f"{key} 的 {field} 应为无重复列表")
        for value in seq:
            check_text(value, field)
    if c["status"] == "open":
        need(not c.get("claim_id") and not any(c[k] for k in TEXT), f"{key} 待领取卡不应携带旧认领")
    else:
        need(OWNER.fullmatch(c["owner"]) and re.fullmatch("[a-f0-9]{32}", str(c.get("claim_id", ""))),
             f"{key} 需要负责人和本次认领编号")
        need(c["approach"] and c["next"] and re.fullmatch(
            r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", c["updated"]), f"{key} 缺少新输入、下一步或时间")
        datetime.strptime(c["updated"], "%Y-%m-%dT%H:%M:%SZ")
        if c["status"] != "active":
            need(c["progress"], f"{key} 缺进展或停研理由")
        if c["status"] in ("closed", "parked"):
            need(c["evidence"], f"{key} 结案要有公开证据")
    return c


def decode(raw, key):
    need(len(raw) <= LIMIT, f"{key} 卡片过长，请将推导另存")
    return validate(json.loads(raw.decode("utf-8"), object_pairs_hook=pairs), key)


def norm(s):
    return "".join(x for x in unicodedata.normalize("NFKC", s).casefold() if not x.isspace())


def unique(cards):
    seen = {}
    for c in cards.values():
        key = norm(c["target"])
        need(key not in seen, f"目标重复，请核对 {seen.get(key)} 和 {c['id']}")
        seen[key] = c["id"]


def local():
    ids = {json.loads(x)["id"] for x in (ROOT / "ledger/records.jsonl").read_text(
        encoding="utf-8").splitlines() if x.strip()}
    cards = {}
    for path in sorted(inside(CARDS).glob("*.json")):
        need(ordinary(path) and path.is_file() and path.stat().st_size <= LIMIT, "无效任务文件")
        c = decode(path.read_bytes(), path.stem)
        need(set(c["records"]) <= ids, f"{path.stem} 引用了不存在的总账编号")
        for name in c["evidence"]:
            need(inside(name).is_file(), f"{path.stem} 缺少证据 {name}")
        cards[c["id"]] = c
    need(cards, "没有缺口卡")
    unique(cards)
    return cards


def git(*args, remote=False):
    result = subprocess.run(["git", *args], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=75, env={**os.environ, "GIT_TERMINAL_PROMPT": "0",
                                             "GCM_INTERACTIVE": "Never"})
    if result.returncode:
        msg = "请检查远端连接、权限和认领冲突，重新 sync" if remote else "请检查本地分支和工作树"
        raise ValueError(f"git {args[0]} 失败。{msg}。不会自动回滚或覆盖提交。")
    return result.stdout.decode("utf-8", "strict").strip("\r\n")


def from_git(sha, key):
    spec = f"{sha}:{CARDS}/{gap_id(key)}.json"
    need(int(git("cat-file", "-s", spec)) <= LIMIT, f"{key} 卡片过大")
    return decode(git("cat-file", "blob", spec).encode("utf-8"), key)


def remote_board():
    # Only inspect immutable blobs. Never check out or execute a teammate's code.
    git("fetch", "--no-tags", "--no-recurse-submodules", "--no-prune", "origin",
        "+refs/heads/main:refs/remotes/origin/main",
        "+refs/heads/work/g-*:refs/remotes/origin/work/g-*", remote=True)
    listing = git("ls-remote", "--heads", "origin", "refs/heads/main", "refs/heads/work/g-*", remote=True)
    tips = {ref.removeprefix("refs/heads/"): sha for sha, ref in
            (row.split() for row in listing.splitlines())}
    need("main" in tips, "未找到远程 main，不能判断占用状态")
    main = tips["main"]
    paths = git("ls-tree", "-r", "--name-only", main, "--", CARDS).splitlines()
    cards = {}
    for path in paths:
        if path.endswith(".json"):
            key = gap_id(Path(path).stem)
            need(path == f"{CARDS}/{key}.json", "任务目录结构不符")
            cards[key] = from_git(main, key)
    need(cards, "远端 main 尚无任务卡，请先合入协作入口")
    unique(cards)
    alerts = []
    for branch, sha in tips.items():
        if branch == "main":
            continue
        key = gap_id(branch.removeprefix("work/"))
        need(key in cards, f"工作分支 {key} 没有对应主线任务，请先核对")
        base = cards[key]
        if base["status"] in ("closed", "parked"):
            alerts.append(f"{key} 主线已收档，工作分支仍在，请核对是否有后续修改")
            continue
        c = from_git(sha, key)
        if c.get("generation", 0) != base.get("generation", 0):
            alerts.append(f"{key} 残留的是旧一轮工作分支，核对后才能重领")
            cards[key] = dict(base, status="stale", owner="待核对")
            continue
        need(c["status"] != "open", f"{branch} 已存在但缺少有效认领，暂停自动操作")
        need(all(c[k] == base[k] for k in FIXED), f"{key} 与主线问题定义不同，请先协商")
        if base["status"] in ACTIVE:
            need(base["claim_id"] == c["claim_id"] and base["owner"] == c["owner"],
                 f"{key} 主线与工作分支的认领不一致")
        cards[key] = c
    return cards, tips, alerts


def pending_sources(main, cards):
    """Show only incoming versions absent from HEAD, including on a research branch."""
    names = git("diff", "--name-status", "--no-renames", "HEAD", main,
                "--", "references/updates")
    for line in names.splitlines():
        status, path = line.split("\t", 1)
        if not re.fullmatch(r"references/updates/\d{4}-\d{2}-\d{2}/[a-z0-9._@~-]+\.json", path):
            continue
        if status != "A":
            desc = "仅本地提交存在" if status == "D" else "两端内容不一致"
            yield f"{desc} {path}，同步前请核对"
            continue
        if Path(path).name.startswith("receipt-"):
            continue
        spec = f"{main}:{path}"
        need(int(git("cat-file", "-s", spec)) <= LIMIT, "远端版本记录过长")
        entry = json.loads(git("cat-file", "blob", spec))
        need(isinstance(entry, dict) and isinstance(entry.get("impact"), dict), "远端来源卡格式异常")
        for field in ("event", "id"):
            check_text(entry.get(field), field)
        related = sorted(entry["impact"].keys() & cards.keys())
        yield f"本地 HEAD 尚无 {entry['event']} {entry['id']} → {', '.join(related)}"


def encoded(card):
    raw = (json.dumps(card, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    decode(raw, card["id"])
    return raw


def change(args, cards):
    key = gap_id(args.gap)
    need(key in cards, f"未登记 {key}。先查重并将新题卡合入 main")
    c = cards[key].copy()
    if args.command == "claim":
        need(c["status"] == "open", f"{key} 当前 {c['status']} {c['owner']}，请联系负责人")
        c.update(status="active", owner=args.owner, approach=args.approach, claim_id=uuid.uuid4().hex)
    else:
        need(c["status"] in ACTIVE and c["owner"] == args.owner, "仅本人可更新进行中的卡")
        need(args.progress.strip(), "须写本次进展或失败行")
        c.update(status=args.state, progress=args.progress)
    c.update(next=args.next, updated=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
    raw = encoded(c)
    if not args.publish:
        print("本地预览，未占用或写入。获准公开后加 --publish，实际状态以远端为准。")
        print(raw.decode("utf-8"))
        return
    branch = f"work/{key}"
    ref = f"refs/heads/{branch}"
    claim = args.command == "claim"
    path = f"{CARDS}/{key}.json"
    need(not git("status", "--porcelain", "--untracked-files=no"),
         "有已跟踪内容未提交，先处理自己的修改。工具不会自动暂存其它文件")
    need(git("branch", "--show-current") == ("main" if claim else branch),
         f"请先切到 {'main' if claim else branch}")
    head = git("rev-parse", "HEAD")
    current, tips, _ = remote_board()
    need(key in current and current[key] == cards[key], "远端认领或定义已有变化，先 sync")
    if claim:
        need(branch not in tips and tips["main"] == head, "远端已占用或 main 未同步")
        git("switch", "--no-track", "-c", branch)
    else:
        need(tips.get(branch) == head, "工作分支不存在或两端提交不同，请先检查并同步")
    need(git("rev-parse", "HEAD") == head and git("branch", "--show-current") == branch,
         "分支已变动，停止写入")
    dest = inside(path)
    need(decode(dest.read_bytes(), key) == cards[key], "本地卡已变化")
    dest.write_bytes(raw)
    git("commit", "--only", "-m", f"{args.command} {key} ({args.owner})", "--", path)
    tip = git("rev-parse", "HEAD")
    need(git("rev-parse", "HEAD^") == head and git("diff", "--name-only", head, tip) == path
         and from_git(tip, key) == c, "提交包含额外内容，未发布，请检查本地提交")
    # Empty expected ref means create-only. For updates the new commit must have
    # exactly the advertised remote head as parent. Never replace a divergent tip.
    expected = "" if claim else head
    report = git("push", "--porcelain", "--no-follow-tags", f"--force-with-lease={ref}:{expected}",
                 "origin", f"{tip}:{ref}", remote=True)
    if claim:
        need(any(line.startswith("*\t") for line in report.splitlines()), "未获得新建分支回执，先 sync")
    need(git("ls-remote", "--heads", "origin", ref, remote=True) == f"{tip}\t{ref}",
         "远程回读未匹配，请 sync 核对")
    if claim:
        git("branch", "--set-upstream-to=origin/" + branch, branch)
    print(f"{key} {c['status']} @{c['owner']} {branch} {tip[:12]}，远端已核对")


def summary(cards, terms, json_out, label, alerts):
    matches = []
    for c in cards.values():
        body = norm(" ".join([*(c[x] for x in (*FIXED, *TEXT, "status")), *c["records"], *c["evidence"]]))
        if all(norm(w) in body for w in terms):
            matches.append(c)
    if json_out:
        print(json.dumps(dict(source=label, cards=matches, warnings=alerts), ensure_ascii=False, indent=2))
        return
    print(label)
    for msg in alerts:
        print("注意", msg)
    for c in matches:
        print(f"{c['id']} [{c['status']}] {c['owner'] or '待认领'} {c['updated']} {c['title']}")
        print("  关联", " ".join(c["records"]) or "无")
        for k, name in (("approach", "输入"), ("progress", "进展"), ("next", "接手")):
            if c[k]:
                print(f"  {name} {c[k]}")
    if not matches:
        print("没有匹配项。仍应检索总账及等价表述。")


def brief(card, cards, independent):
    if independent:
        print("独立试算题面（只裁剪任务卡，尚须核对命题本身是否泄露结论）")
        print(card["target"])
        print("先写最危险一步、反例条件和预期量级。固定判断后再对照原推导。")
        return
    print(card["id"], card["title"])
    for name, k in (("目标", "target"), ("已知", "baseline"), ("检验", "test"), ("停止", "stop"),
                    ("进展", "progress"), ("下一步", "next")):
        if card[k]:
            print(name, card[k])
    ids = set(card["records"])
    for line in (ROOT / "ledger/records.jsonl").read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            if row["id"] in ids:
                print(row["id"], row["status"], row["idea"])
    for other in cards.values():
        shared = sorted(ids.intersection(other["records"]))
        if shared and other != card:
            print("共用依据", ",".join(shared), other["id"], other["title"])
    for path in card["evidence"]:
        print("证据", path)
    print("对应文献变动请运行 python -I -B tools/daily.py list --gap", card["id"])


def cli():
    parser = argparse.ArgumentParser(description="整数 1+1 协作。默认只读，发布只涉及指定工作分支的一张卡。")
    cmds = parser.add_subparsers(dest="command", required=True)
    for op in ("status", "sync"):
        p = cmds.add_parser(op, help="读本地卡" if op == "status" else "取远程进展，不合并、不切分支")
        p.add_argument("terms", nargs="*", help="所有关键词均需命中")
        p.add_argument("--json", action="store_true")
    cmds.add_parser("check", help="校验任务、证据、总账编号和重复目标")
    rota = cmds.add_parser("duty", help="按北京时间建议查新人选，不自动派单")
    rota.add_argument("--date", help="YYYY-MM-DD，默认今天")
    rota.add_argument("--members", nargs=3, metavar="LOGIN", help="三人登录名，选填，不写入仓库")
    p = cmds.add_parser("show")
    p.add_argument("gap")
    p = cmds.add_parser("brief", help="接手一个缺口，或只抽取题面")
    p.add_argument("gap")
    p.add_argument("--independent", action="store_true")
    for op in ("claim", "update"):
        p = cmds.add_parser(op, help="预览认领或进度，显式 --publish 才提交并推送单卡")
        p.add_argument("gap")
        p.add_argument("--owner", required=True, help="本人 GitHub 登录名")
        p.add_argument("--next", required=True, help="下一步或交接条件")
        p.add_argument("--publish", action="store_true", help="提交并推送到 origin 的 work/<gap>")
        if op == "claim":
            p.add_argument("--approach", required=True, help="新输入，区别于旧机制之处")
        else:
            p.add_argument("--progress", required=True, help="已知增量、证据或最早失败的步骤")
            p.add_argument("--state", choices=ACTIVE, default="active")
    args = parser.parse_args()
    if args.command == "duty":
        day = date.fromisoformat(args.date) if args.date else datetime.now(timezone(timedelta(hours=8))).date()
        members = sorted(args.members or ["A", "B", "C"], key=str.casefold)
        need(len({m.casefold() for m in members}) == 3 and all(OWNER.fullmatch(m) for m in members),
             "请给出三位不同的 GitHub 登录名")
        slot = (day - date(2026, 12, 24)).days % 3
        print(day, "北京时间，建议值日", members[slot], "替补", members[(slot+1)%3], "（未派单）")
        return
    if args.command == "sync":
        cards, tips, alerts = remote_board()
        alerts.extend(pending_sources(tips["main"], cards))
        summary(cards, args.terms, args.json, "远端 main " + tips["main"][:12] + " 和工作分支（未合并）", alerts)
        return
    cards = local()
    if args.command == "check":
        print(f"已校验 {len(cards)} 张卡。数学等价性需按原式复核。")
    elif args.command in ("show", "brief"):
        need(args.gap in cards, "没有这个缺口")
        if args.command == "show":
            print(encoded(cards[args.gap]).decode("utf-8"))
        else:
            brief(cards[args.gap], cards, args.independent)
    elif args.command == "status":
        summary(cards, args.terms, args.json, "本地快照，认领前请先 sync", [])
    else:
        change(args, cards)


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")
    try:
        cli()
    except (ValueError, OSError, KeyError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"协作检查停止。{exc}")
