"""Integer Goldbach theory experiments. Local drafts never replace the public ledger."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

if sys.flags.isolated or getattr(sys.flags, "safe_path", False):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from research import ROOT, is_link, read_ledger


WORK = ROOT / ".local" / "theory"
SKILL = ROOT / ".agents" / "skills" / "integer-goldbach-parity"
TRACKS = ("structure", "estimate", "construction")
SCOPES = ("finite", "identity", "conditional", "average", "subsequence", "eventual", "all_even")
ACTIONS = ("incubate", "switch", "pause", "review", "archive")
SOURCES = ("desk", "arxiv", "hexagon")
EXTRA_SOURCES = ("zenodo", "forum", "github")
TEXT = ("finding", "keep", "first_gap", "next_test", *SOURCES)
FILES = ("evidence", "checks", "independent_review", "lean")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def ordinary(path):
    """Reject symlinks and Windows reparse points, including in parents."""
    current = ROOT
    for part in path.relative_to(ROOT).parts:
        require(part not in (".", "..") and ":" not in part, "无效路径")
        current = current / part
        try:
            require(not is_link(current), f"不读取链接或联接目录 {part}")
        except FileNotFoundError:
            break
    require(path.resolve().is_relative_to(ROOT), "路径超出仓库")
    return path


def read(path):
    return ordinary(path).read_bytes()


def load(path, strict=False):
    def unique(pairs):
        data = {}
        for key, value in pairs:
            require(key not in data, f"{path.name} 含重复 JSON 字段 {key}")
            data[key] = value
        return data

    options = {"object_pairs_hook": unique} if strict else {}
    data = json.loads(read(path).decode("utf-8-sig"), **options)
    require(isinstance(data, dict), f"{path.name} 须为 JSON 对象")
    return data


def load_modern(path):
    return load(path, strict=True)


def text_fields(data, keys):
    for key in keys:
        require(isinstance(data.get(key), str) and data[key].strip(), f"缺少 {key}")


def v2():
    # Old isolated entrypoints can still be copied with research.py alone.
    import theory_protocol
    return theory_protocol


def is_modern(plan):
    return "protocol" in plan and v2().modern(plan)


def decision(folder, plan, preview=False):
    modern = is_modern(plan)
    data = load(folder / "decision.json", strict=modern)
    fields = {"action", "scope", "records", *TEXT, *FILES}
    scopes = SCOPES
    if modern:
        fields.add("impact")
        if v2().has_p5(plan):
            fields.add("p5")
        scopes += ("order",)
        if v2().legacy_decision(plan):
            scopes += ("estimate", "construction")
        else:
            fields.update(EXTRA_SOURCES)
            v2().nonempty(data, (*SOURCES, *EXTRA_SOURCES))
    require(set(data) == fields, f"请按本轮协议字段填写 decision.json，核对 {sorted(set(data) ^ fields)}")
    require(data["action"] in ACTIONS or (preview and data["action"] == ""),
            "action 可选 " + ", ".join(ACTIONS))
    require(data["scope"] in scopes, "scope 可选 " + ", ".join(scopes))
    text_fields(data, TEXT)
    refs = data["records"]
    require(isinstance(refs, list) and all(isinstance(r, str) for r in refs), "records 应为总账编号数组")
    require(len(set(refs)) == len(refs), "重复的总账编号")
    hashes = {}
    metadata = ("decision.json", "plan.json", "plan.sha256", "seal.json")
    if modern:
        metadata += ("unlock.md",)
    protected = [ordinary(folder / name) for name in metadata]
    for field in FILES:
        require(isinstance(data[field], list), f"{field} 应为本次实验的文件列表")
        if modern:
            require(all(isinstance(x, str) for x in data[field])
                    and len(set(data[field])) == len(data[field]), "证据条目内不能重复")
        for name in data[field]:
            require(isinstance(name, str) and not Path(name).anchor and "\\" not in name
                    and all(p and not p.startswith(".") and not p.endswith((" ", "."))
                            for p in name.split("/")), "请用本次实验目录内的相对路径")
            path = ordinary(folder / name)
            require(path.resolve().is_relative_to(folder) and path.is_file()
                    and path.name.casefold() not in metadata
                    and not any(p.exists() and path.samefile(p) for p in protected),
                    "请提供独立的本轮证据文件")
            content = read(path)
            require(content.strip(), f"证据为空 {name}")
            hashes[name] = sha(content)
    require(data["evidence"], "须保存推导、反例或停止依据")
    reviews = {hashes[p] for p in data["independent_review"]}
    require(reviews.isdisjoint(hashes[p] for p in data["evidence"] + data["checks"]),
            "复算或原推导不能兼作独立审稿")
    if data["lean"]:
        require(data["checks"] and reviews, "形式化交付须列出机检和独立审稿")
        if modern:
            reach = data.get("impact", {}).get("reach") if isinstance(data.get("impact"), dict) else None
            require(data["scope"] not in ("finite", "conditional", "average") or reach in ("model", "aux"),
                    "有限、条件或平均的试验不能冒作真逐偶数的形式化交付")
    if data["action"] == "archive":
        require(refs, "正式归档前请关联总账编号，未定稿可选 pause 或 review")
        if data["scope"] in ("eventual", "all_even"):
            require(data["checks"] and reviews, "逐偶数证明候选须先机检和独立审稿")
    return data, hashes


def inspect():
    raw, records = read_ledger()
    version = sha(raw)
    home = ordinary(WORK)
    if home.exists():
        require(home.is_dir(), "本地实验工作区须是普通目录")
    runs = [p for p in home.glob("Z[0-9]*") if p.is_dir()]
    markers = {p.stem for p in home.glob("Z[0-9]*.sha256")}
    require(markers <= {p.name for p in runs}, "本地记录目录缺失，请核对备份")
    previous = active = parent = None
    history = {}
    for i, d in enumerate(sorted(runs, key=lambda p: (len(p.name), p.name)), 1):
        key = f"Z{i:04d}"
        require(d.name == key and active is None, "工作编号不连续或存在未结束的前轮")
        stamp = sha(read(d / "plan.json"))
        require(stamp == read(d / "plan.sha256").decode("ascii").strip(), f"{key} 计划已变动")
        plan = load(d / "plan.json")
        require(plan["previous"] == parent and plan["id"] == key, f"{key} 来源不一致")
        modern = is_modern(plan)
        entry = dict(id=key, plan=plan, folder=d.relative_to(ROOT).as_posix())
        if modern:
            plan = load_modern(d / "plan.json")
            entry["plan"] = plan
            unlock = ordinary(d / "unlock.md")
            raw = read(unlock) if unlock.exists() else None
            v2().validate_plan(plan, records, history, raw, sha)
        dest = d / "decision.json"
        require(ordinary(dest).is_file(), f"{key} 缺少 decision.json")
        if ordinary(d / "seal.json").is_file():
            parent = sha(read(d / "seal.json"))
            require(key in markers and parent == read(home / (key + ".sha256")).decode("ascii").strip(),
                    f"{key} 封存指纹不一致")
            receipt = load(d / "seal.json", strict=modern)
            result, proof = decision(d, plan)
            if modern:
                gate = v2().assess(plan, result, d, proof, history, ordinary, read, load_modern, sha, False)
                require(receipt.get("gate") == gate, f"{key} 协议判决或续票变动")
                entry["gate"] = gate
            require(receipt["plan"] == stamp and receipt["decision"] == sha(read(dest))
                    and receipt["evidence"] == proof, f"{key} 证据变动，请核查备份")
            entry.update(decision=result, hashes=proof)
            previous = dict(id=key, decision=result, ledger_changed=receipt["ledger"] != version)
            if modern:
                previous["gate"] = entry["gate"]
        else:
            require(key not in markers, f"{key} 封存文件缺失，不可当作未完计划")
            try:
                draft = "started" if any(load(dest).values()) else "empty"
            except ValueError:
                draft = "invalid_json"
            active = dict(id=key, folder=d.relative_to(ROOT).as_posix(), plan=plan,
                          ledger_changed=plan["ledger"] != version, draft=draft)
            entry["draft"] = draft
        history[key] = entry
    return records, version, active, previous, parent, len(runs), history


def begin(args, version, active, parent, count, records, history):
    require(not active, "请接续已有计划，不重复立项")
    key = f"Z{count+1:04d}"
    plan = dict(id=key, previous=parent, ledger=version, track=args.track, claim=args.claim,
                step=args.step, test=args.test, stop=args.stop)
    text_fields(plan, ("claim", "step", "test", "stop"))
    draft = dict(scope="", action="", records=[], **{k: "" for k in TEXT}, **{k: [] for k in FILES})
    # Keep legacy receipts readable, but never start a round without a gap.
    unlock_bytes = v2().make_plan(args, plan, records, history, WORK, read, sha)
    draft.update(dict.fromkeys(EXTRA_SOURCES, ""))
    draft["impact"] = v2().fresh_impact()
    draft["p5"] = dict(status="", basis="", old=None, new=None)
    ordinary(WORK).mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=WORK, prefix=".plan-") as temp:
        folder = Path(temp) / key
        folder.mkdir()
        (folder / "team").mkdir()
        if unlock_bytes is not None:
            (folder / "unlock.md").write_bytes(unlock_bytes)
        for name, value in (("plan.json", plan), ("decision.json", draft)):
            (folder / name).write_text(encode(value), encoding="utf-8")
        (folder / "plan.sha256").write_text(sha(read(folder / "plan.json")), encoding="ascii")
        folder.rename(WORK / key)
    return dict(active=key, folder=(WORK / key).relative_to(ROOT).as_posix())


def seal(key, active, records, version, history):
    require(active and active["id"] == key, "请指定当前活动的实验编号")
    d = WORK / key
    digest = sha(read(d / "decision.json"))
    plan = active["plan"]
    modern = is_modern(plan)
    result, hashes = decision(d, plan)
    require(set(result["records"]) <= records.keys(), "引用了总账不存在的编号")
    data = dict(plan=sha(read(d / "plan.json")), decision=digest, evidence=hashes, ledger=version)
    if modern:
        prior = {k: item for k, item in history.items() if k != key}
        data["gate"] = v2().assess(plan, result, d, hashes, prior, ordinary, read, load_modern, sha, False)
        require(all(sha(read(d / name)) == digest for name, digest in hashes.items()),
                "本轮证据在核验期间变动")
    require(data["plan"] == read(d / "plan.sha256").decode("ascii").strip()
            and digest == sha(read(d / "decision.json")), "文件在核验期间变动")
    with tempfile.TemporaryDirectory(dir=d, prefix=".seal-") as temp:
        receipt = Path(temp) / "seal.json"
        receipt.write_text(encode(data), encoding="utf-8")
        os.link(receipt, d / "seal.json")
        with (WORK / (key + ".sha256")).open("x", encoding="ascii") as out:
            out.write(sha(read(receipt)))
    result = dict(sealed=key, evidence_files=len(hashes), ledger_modified=False)
    if modern:
        result["gate"] = data["gate"]
    return result


def audit():
    """Rebuild the arithmetic support from definitions, not a stored label table."""
    results = {}
    for case in ("short", "dual", "signed"):
        script = ordinary(SKILL / "scripts" / "certificate.py")
        sample = ordinary(SKILL / "examples" / (case + ".json"))
        proc = subprocess.run([sys.executable, "-I", "-B", str(script), str(sample)],
                              cwd=ROOT, capture_output=True, encoding="utf-8", errors="replace")
        require(not proc.returncode, proc.stderr)
        results[case] = json.loads(proc.stdout)
    short, dual, signed = (results[k] for k in ("short", "dual", "signed"))
    require((short["N"], short["rows"], short["reference_prime_count"], short["prime_mass"]) == (846, 29, 2, "0")
            and short["binary"] and (dual["N"], dual["support"], dual["prime_mass_lower"]) == (846, 8, "1/2")
            and (signed["N"], signed["rows"], signed["reference_prime_count"], signed["prime_mass"]) ==
            (60666, 560, 1, "0") and signed["binary"], "有限证书与预期结果不一致")
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="mode", required=True)
    sub.add_parser("status").add_argument("--detail", action="store_true", help="独立推导后再读上轮判决")
    sub.add_parser("gaps").add_argument("words", nargs="*", help="按词检索稳定缺口")
    sub.add_parser("recall").add_argument("ids", nargs="+", help="回读 Z 轮或总账编号")
    sub.add_parser("roles", help="显示分工，不启动代理")
    sub.add_parser("assess", help="只预览分流，不封存、不发票")
    sub.add_parser("audit", help="统计实际封存的范围，不审核数学正确性")
    sub.add_parser("backtest", help="回放实际存在的整数协议 2 封存").add_argument("--rows", action="store_true")
    sub.add_parser("stress", help="运行隔离入口正反测试，不改真实轮次")
    new = sub.add_parser("begin")
    new.add_argument("--track", required=True, choices=TRACKS)
    for field in ("claim", "step", "test", "stop"):
        new.add_argument("--" + field, required=True)
    new.add_argument("--protocol", choices=(2,), type=int, default=2, help="旧格式只供接续和复核")
    new.add_argument("--forbidden-ops", required=True, help="本轮禁用的旧操作及其失效条件，见 METHOD.md#forbidden_ops 与 IP-54")
    new.add_argument("--p5", choices=("ratio", "direct"), required=True,
                     help="缩窗或细化用 ratio 比误差/余量，独立构造等用 direct 写直接检验")
    new.add_argument("--goal", choices=("eventual", "all_even", "subsequence", "order"))
    new.add_argument("--team", choices=("six", "solo"))
    for field in ("gap", "lever", "before", "win"):
        new.add_argument("--" + field, required=True)
    new.add_argument("--unlock")
    new.add_argument("--uses", nargs="+", default=[])
    sub.add_parser("seal").add_argument("id")
    sub.add_parser("check").add_argument("--full", action="store_true", help="另跑 verify.py --reproduce")
    args = cli.parse_args()
    records, ver, active, previous, parent, count, history = inspect()
    if args.mode == "begin":
        return begin(args, ver, active, parent, count, records, history)
    if args.mode == "seal":
        return seal(args.id, active, records, ver, history)
    if args.mode == "gaps":
        return v2().gaps(history, args.words)
    if args.mode == "recall":
        result = []
        for key in args.ids:
            require(key in history or key in records, f"没有编号 {key}")
            result.append(history[key] if key in history else records[key])
        return result
    if args.mode == "audit":
        return v2().audit(history, active["id"] if active else None)
    if args.mode == "backtest":
        return v2().backtest(history, args.rows)
    if args.mode == "stress":
        return v2().stress(ROOT, ordinary)
    if args.mode in ("roles", "assess"):
        require(active, "没有未封存的整数计划；命令不立项")
        key, plan = active["id"], active["plan"]
        if args.mode == "roles":
            result = v2().roles(history[key])
            if is_modern(plan):
                d = WORK / key
                result["plan_sha256"] = sha(read(d / "plan.json"))
                p = ordinary(d / v2().PREFLIGHT)
                result["preflight_sha256"] = sha(read(p)) if p.is_file() else None
            return result
        if not is_modern(plan):
            return dict(id=key, protocol=1, route="legacy_unrated", ticket=False, math_certified=False,
                        note="原样接续旧计划，不补造新版预检、审稿或续投资格。")
        if active["draft"] == "invalid_json":
            raise ValueError("未完判决草稿不是完整 JSON")
        d = WORK / key
        draft = load_modern(d / "decision.json")
        pre = v2().preflight_status(d, ordinary, load_modern)
        unmet = [k for k, item in (pre or {}).items() if item["verdict"] != "pass"]
        waiting_for_team = plan["team"] == "six" and pre is not None and not unmet
        missing_review = []
        missing_declared = False
        for role in ("challenge", "replay", "value"):
            path = v2().ROLES[role]
            listed = any(isinstance(draft.get(k), list) and path in draft[k] for k in FILES)
            if (listed or waiting_for_team) and not ordinary(d / path).exists():
                missing_review.append(path)
                missing_declared |= listed
        note = ("尚未收到 " + "、".join(missing_review) + "。预览只列缺件，未发放续票。"
                if missing_review else "请填写实际结果和证据。未发放任何续票。")
        pending = dict(id=key, protocol=2, route="pending", ticket=False, math_certified=False,
                       preflight=pre, unmet=unmet, missing_review=missing_review, note=note)
        if (not draft.get("scope") and not draft.get("evidence")) or missing_declared:
            return pending
        result, proof = decision(d, plan, preview=True)
        require(set(result["records"]) <= records.keys(), "引用了总账不存在的编号")
        prior = {k: item for k, item in history.items() if k != key}
        gate = v2().assess(plan, result, d, proof, prior, ordinary, read, load_modern, sha, True)
        # An absent, unclaimed report must not hide a verified negative review.
        return pending if missing_review and gate["route"] == "reassess" else gate
    report = dict(records=len(records), active=active, sealed=count-int(bool(active)))
    if args.mode == "status":
        if active and is_modern(active["plan"]):
            report["protocol"] = 2
        if previous:
            report["previous"] = previous if args.detail else {k: previous[k] for k in ("id", "ledger_changed")}
        report["next"] = ("先核对总账变动，谨慎使用旧计划。" if (active or previous or {}).get("ledger_changed") else "")
        report["next"] += ("接续当前目录的独立推导，核对草稿与证据。" if active else
                           "先从定义独立写出第一步，再查 prior、gaps 和原文。正式攻关对照 METHOD.md#forbidden_ops 和 IP-54 冻结操作与 P5。同缺口只凭票传递一次。")
    else:
        require(not active or active["draft"] != "invalid_json", "未完判决草稿不是完整 JSON")
        report["certificates"] = audit()
        if args.full:
            subprocess.run([sys.executable, "-E", "-S", "-B", "-X", "utf8", "verify.py", "--reproduce"],
                           cwd=ROOT, check=True)
            report["reproduced"] = True
    return report


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    try:
        print(encode(main()), end="")
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit(f"本地核验或交接未完成。{exc}")
