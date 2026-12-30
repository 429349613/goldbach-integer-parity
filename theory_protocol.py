"""Protocol 2 for the integer desk: declarations, receipts, no proof authority.

This module has no imports from the CLI; call sites hand it checked file operations.
Only the established CLI's begin/seal commands write research records.
"""
from collections import Counter
from fractions import Fraction
import json
import re
import subprocess
import sys
import unicodedata

GOALS = ("eventual", "all_even", "subsequence", "order")
DECISION_SCHEMA = 3
TEAMS = ("six", "solo")
ROLES = {
    "target": "team/target.md",
    "attack": "team/attack.md",
    "invent": "team/invent.md",
    "challenge": "team/challenge.json",
    "replay": "team/replay.md",
    "value": "team/value.json",
}
ROLE_DUTY = {
    "target": "从定义归约：同一支撑、真正量词、缺口所在行。",
    "attack": "从定义独立提出第一条机制，列真实算术约束、主项、费用与未付项。",
    "invent": "隔离第一路，从定义发明不同操作，保留回代和可证伪预测。",
    "challenge": "不共享候选代码，独立反测三族、奇零解和重优化对手。",
    "replay": "用独立算法/公式复算，冻结留出范围。",
    "value": "盲判缺口、删除效果、未付项和 P5，独立否决无效续投。",
}
PREFLIGHT = "team/preflight.json"
GAP = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+){0,7}\Z")
UNLOCK = re.compile(r"[a-z][a-z0-9_-]{0,60}\.md\Z")
PLAN_FIELDS = {"protocol", "decision_schema", "goal", "gap", "lever", "before", "win", "team", "uses",
               "phase", "gap_parent", "unlock", "id", "previous", "ledger",
               "track", "claim", "step", "test", "stop"}
IMPACT_FIELDS = {"kind", "reach", "new", "after", "remaining", "without", "consumer", "budget"}
KINDS = ("bound", "construction", "operation", "obstruction", "sample", "repeat")
REACH = ("endpoint", "total", "piece", "aux", "model")
PRE_KEYS = ("main_term", "coefficients", "margin")
PRE_RESULT = ("pass", "fail", "unknown")
CH_FIELDS = {"verdict", "attempt", "boundary", "delta", "author", "plan_sha256", "preflight_sha256"}
VA_FIELDS = {"vote", "gap", "effect", "why", "deletion", "kill", "author",
             "plan_sha256", "preflight_sha256"}
TERMINAL = frozenset(GOALS)


def need(test, message):
    if not test:
        raise ValueError(message)


def norm(text):
    return "".join(c for c in unicodedata.normalize("NFKC", text).casefold() if c.isalnum())


def math_key(text):
    # Preserve signs, powers, and case while ignoring cosmetic spacing.
    return "".join(c for c in unicodedata.normalize("NFC", text)
                   if not c.isspace()).strip("。.，,;；!！?？")


def nonempty(data, fields):
    for key in fields:
        x = data.get(key)
        need(isinstance(x, str) and norm(x) and norm(x) not in {"todo", "tbd", "待填", "占位"},
             f"缺少 {key}")


def modern(plan):
    version = plan.get("protocol", 1)
    need(type(version) is int and version in (1, 2), "未知立项协议")
    return version == 2


def legacy_decision(plan):
    # The frozen plan, never the editable decision, selects the receipt rules.
    return plan.get("protocol") == 2 and "decision_schema" not in plan


def has_p5(plan):
    # Select by frozen plan so that replay never changes a historical receipt.
    return plan.get("decision_schema") == 3


def fresh_impact():
    return dict(kind="", reach="", new=False, after="", remaining="", without="", consumer="", budget=None)


def grouped(history):
    catalogue = {}
    legacy = {}
    for key, entry in history.items():
        plan, decided = entry["plan"], entry.get("decision")
        if modern(plan):
            gap, label = plan["gap"], plan["before"]
            legacy.setdefault(math_key(label), gap)
        elif decided:
            label = decided["first_gap"]
            gap = legacy.setdefault(math_key(label), f"g-{key.lower()}")
        else:
            continue
        row = catalogue.setdefault(gap, dict(gap=gap, label=label, history=[]))
        row["history"].append(key)
        row["last"] = key
        gate = entry.get("gate")
        row["last_route"] = gate["route"] if gate else ("legacy_unrated" if decided else "active")
        row["ticket"] = bool(gate and gate["ticket"])
    return catalogue


def gaps(history, words):
    terms = [norm(w) for w in words if norm(w)]
    return [row for row in grouped(history).values()
            if all(term in norm(" ".join([row["gap"], row["label"], *row["history"]]))
                   for term in terms)]


def unlock_record(raw, plan, sha):
    data = {}
    for line in raw.decode("utf-8-sig").splitlines():
        key, _, value = line.partition(" ")
        if key in ("GAP", "PREVIOUS", "INPUT", "DELTA", "TEST"):
            need(key not in data and value.strip(), f"解冻文件重复或缺空 {key}")
            data[key] = value.strip()
    need(set(data) == {"GAP", "PREVIOUS", "INPUT", "DELTA", "TEST"}
         and data["GAP"] == plan["gap"] and data["PREVIOUS"] == plan["gap_parent"],
         "解冻文件缺五行或未对应本缺口最新轮")
    substantive = "\x1f".join(norm(data[key]) for key in ("INPUT", "DELTA", "TEST"))
    need(all(norm(data[key]) for key in ("INPUT", "DELTA", "TEST")), "新输入不能只写标点")
    result = dict(sha256=sha(raw), content=sha(substantive.encode("utf-8")))
    if has_p5(plan):
        nonempty(data, ("INPUT", "DELTA", "TEST"))
        need(math_key(data["TEST"]) == math_key(plan["test"]), "解冻 TEST 须与本轮 --test 一致")
        result["input_sha256"] = sha(math_key(data["INPUT"]).encode("utf-8"))
    return result


def gap_phase(plan, history, proposed_unlock):
    catalog = grouped(history)
    row = catalog.get(plan["gap"])
    other = [r for r in catalog.values() if math_key(r["label"]) == math_key(plan["before"])
             and r["gap"] != plan["gap"]]
    need(not other, "同一前界已有缺口编号；不能更名重新取票")
    before = plan["before"]
    for entry in history.values():
        old = entry["plan"]
        if math_key(old["claim"]) == math_key(plan["claim"]) and math_key(old["test"]) == math_key(plan["test"]):
            raise ValueError("原命题与原检验重复；空格标点不构成新机制")
        if modern(old):
            need((math_key(old["lever"]), math_key(old["test"])) !=
                 (math_key(plan["lever"]), math_key(plan["test"])),
                 "旧操作与检验不变；不能重新取票")
            if old["gap"] != plan["gap"]:
                if has_p5(plan):
                    need(math_key(old["before"]) != math_key(before),
                         "已有轮次使用同一前界；不能更名重新取票")
                need((math_key(old["lever"]), math_key(old["win"])) !=
                     (math_key(plan["lever"]), math_key(plan["win"])),
                     "旧操作与预期胜点不变；不能换缺口重新取票")
    if row is None:
        need(not plan["gap"].startswith("g-z") and not proposed_unlock,
             "g-z 前缀保留历史缺口；新缺口不能伪装解冻")
        return "probe", None
    last = row["last"]
    need(last in plan["uses"], f"接续 {plan['gap']} 须在 --uses 引用最新轮 {last}")
    if proposed_unlock:
        old_levers = [history[key]["plan"].get("lever", "") for key in row["history"]]
        need(all(math_key(x) != math_key(plan["lever"]) for x in old_levers), "解冻须有不同的实质操作")
        return "reopen", last
    need(row["ticket"], "该缺口没有未用的续投资格；须独立新输入解冻或真正换机制")
    if has_p5(plan):
        designated = history[last]["decision"]["next_test"]
        need(math_key(plan["test"]) == math_key(designated),
             "续票只允许原判决 next_test 指定的传递试验")
    return "consume", last


def make_plan(args, plan, records, history, home, read, sha):
    plan.update(protocol=2, decision_schema=DECISION_SCHEMA, goal=args.goal or "eventual", team=args.team or "six",
                gap=args.gap, lever=args.lever, before=args.before, win=args.win, uses=args.uses or [],
                forbidden_ops=args.forbidden_ops, p5=args.p5)
    nonempty(plan, ("gap", "lever", "before", "win"))
    raw = None
    if args.unlock:
        need(bool(UNLOCK.fullmatch(args.unlock)), "解冻文件名使用本地 inputs 内的安全短名")
        raw = read(home / "inputs" / args.unlock)
    plan["phase"], plan["gap_parent"] = gap_phase(plan, history, bool(raw))
    plan["unlock"] = (dict(name=args.unlock, **unlock_record(raw, plan, sha))
                      if raw is not None else None)
    validate_plan(plan, records, history, raw, sha)
    return raw


def validate_plan(plan, records, history, unlock_bytes, sha):
    if legacy_decision(plan):
        need(set(plan) == PLAN_FIELDS - {"decision_schema"}, "旧协议 2 计划字段不完整")
    else:
        need(type(plan["decision_schema"]) is int and plan["decision_schema"] in (2, DECISION_SCHEMA),
             "未知的协议 2 判决格式")
        fields = PLAN_FIELDS | {"forbidden_ops", "p5"} if has_p5(plan) else PLAN_FIELDS
        need(set(plan) == fields, "协议 2 计划字段不完整")
        if has_p5(plan):
            nonempty(plan, ("forbidden_ops",))
            need(plan["p5"] in ("direct", "ratio"), "P5 须预先指定 ratio 或 direct")
    need(plan["goal"] in GOALS and plan["team"] in TEAMS, "目标范围或队伍选择不符")
    nonempty(plan, ("gap", "lever", "before", "win", "claim", "step", "test", "stop"))
    need(math_key(plan["before"]) != math_key(plan["win"]), "预期改变与旧界完全相同")
    need(bool(GAP.fullmatch(plan["gap"])) and len(plan["gap"]) <= 64, "缺口用小写稳定短名")
    uses = plan["uses"]
    need(isinstance(uses, list) and all(isinstance(u, str) for u in uses)
         and len(set(uses)) == len(uses)
         and set(uses) <= (set(records) | set(history)),
         "来源必须是已存在的总账编号、已封存 Z，且不得重复")
    expected = gap_phase(plan, history, unlock_bytes is not None)
    need(expected == (plan["phase"], plan["gap_parent"]), "立项阶段、上次续票或历史不符")
    if unlock_bytes is None:
        need(plan["unlock"] is None, "有解冻声明但无冻结原件")
    else:
        u = plan["unlock"]
        need(isinstance(u, dict) and isinstance(u.get("name"), str) and UNLOCK.fullmatch(u["name"]),
             "解冻元数据错误")
        info = unlock_record(unlock_bytes, plan, sha)
        need(u == dict(name=u["name"], **info), "解冻证据或指纹不符")
        for entry in history.values():
            old = entry["plan"].get("unlock")
            need(not old or old["content"] != info["content"], "同一新输入不能用在第二次解冻")
            if old and has_p5(plan) and entry["plan"]["gap"] == plan["gap"]:
                need(old.get("input_sha256") != info["input_sha256"],
                     "同一缺口不能仅换 DELTA 或 TEST 重用解冻 INPUT")


def roles(entry):
    plan = entry["plan"]
    if not modern(plan):
        return dict(id=entry["id"], protocol=1, team=None, status="legacy_active",
                    assigned_by_cli=False, files={}, note="旧立项按原口径续接，不追补假造角色或续票")
    solo = plan["team"] == "solo"
    return dict(id=entry["id"], protocol=2, team=plan["team"], phase=plan["phase"],
                gap=plan["gap"], assigned_by_cli=False, preflight=PREFLIGHT,
                files=({} if solo else {role: dict(path=path, duty=ROLE_DUTY[role])
                                        for role, path in ROLES.items()}),
                note=("单人记录可仅列实际推导文件，未做的复算、反审和形式化留空数组。单人不获续票。"
                      if solo else "只列文件分工，不能证明代理身份、独立性或已实际运行。"))


def exact(value):
    need(type(value) is int or isinstance(value, str)
         and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", value) is not None,
         "精确预算必须为整数或分数字符串，拒绝浮点、布尔及非正分母")
    return Fraction(value)


def check_p5(mode, data):
    """Check declared comparable bounds only. Evidence and scope still need review."""
    need(isinstance(data, dict) and set(data) == {"status", "basis", "old", "new"},
         "P5 须给 status、basis、old、new")
    nonempty(data, ("basis",))
    status = data["status"]
    if status != "bounded":
        need(status in ("unknown", "model", "failed") or (mode == "direct" and status == "direct"),
             "P5 状态与冻结的检验方式不符")
        need(data["old"] is None and data["new"] is None, "P5 无精确比较时 old、new 应为 null")
        return dict(status=status, passed=status == "direct")
    need(mode == "ratio", "P5 比值检验须在立项时选 ratio")

    def ratio(pair):
        need(isinstance(pair, dict) and set(pair) == {"error", "margin"},
             "P5 每一侧须给 error 和 margin")
        error, margin = exact(pair["error"]), exact(pair["margin"])
        need(error >= 0 and margin > 0, "P5 误差须非负、余量须严格为正；无正余量时用 failed")
        return error / margin

    old, new = ratio(data["old"]), ratio(data["new"])
    return dict(status=status, old=str(old), new=str(new), passed=new < old)


def checked_budget(budget):
    if budget is None:
        return None
    need(isinstance(budget, dict) and set(budget) == {"old", "main", "losses", "unpaid"},
         "预算须给旧界、主项、全部损失及未付项")
    un = budget["unpaid"]
    need(isinstance(un, list) and all(isinstance(x, str) and x.strip() for x in un)
         and len(set(norm(x) for x in un)) == len(un), "unpaid 须为不同的非空项")
    loss = budget["losses"]
    need(isinstance(loss, dict) and all(isinstance(k, str) and k.strip() for k in loss),
         "losses 须是命名损失对象")
    old, main = exact(budget["old"]), exact(budget["main"])
    values = [exact(v) for v in loss.values()]
    need(all(x >= 0 for x in values), "损失须非负")
    net = main - sum(values)
    return dict(old=str(old), net=str(net), gain=str(net-old) if not un else None, unpaid=un,
                strictly_improved=not un and net > old, strictly_positive=not un and net > 0)


def impact_ok(data, plan):
    value = data["impact"]
    need(isinstance(value, dict) and set(value) == IMPACT_FIELDS, "impact 的字段不完整")
    nonempty(value, ("after", "remaining", "without", "consumer"))
    kind, reach = value["kind"], value["reach"]
    need(kind in KINDS and reach in REACH and type(value["new"]) is bool, "新增种类或可达范围无效")
    need(kind != "repeat" or not value["new"], "重复结果不能称实质新增")
    budget = checked_budget(value["budget"])
    need(reach != "endpoint" or data["scope"] in TERMINAL, "终点须声明实际量词或自然量级")
    if legacy_decision(plan):
        need(data["scope"] not in TERMINAL or reach == "endpoint", "旧判决的实际量词与终点标签不匹配")
    else:
        need(reach != "total" or data["scope"] in TERMINAL, "整体改善须声明实际量词或自然量级")
    need(data["scope"] not in ("finite", "conditional", "average") or reach not in ("endpoint", "total", "piece"),
         "有限、条件或平均不能冒充逐偶数的真实增益")
    need(reach != "piece" or kind in ("bound", "construction", "operation"), "分项增益须有实际界、构造或操作")
    if reach in ("endpoint", "total"):
        need(value["new"] and kind in ("bound", "construction"), "整体主张须是新的定量界或构造")
        need(data["scope"] not in ("finite", "identity", "conditional", "average"),
             "不能把有限、平均或条件结果标为整体或终点")
        if reach == "endpoint":
            coverage = {"subsequence": TERMINAL, "eventual": {"eventual", "all_even", "order"},
                        "all_even": {"all_even"}, "order": {"order"}}
            need(data["scope"] in coverage[plan["goal"]], "结果范围尚未达到立项终点")
        if budget:
            need(budget["strictly_improved"], "仍有未付项或净增益不严格，不能声明整体结果")
            if reach == "endpoint":
                need(budget["strictly_positive"], "终点净余量须严格为正")
    return value, budget


def preflight_status(folder, ordinary, load):
    path = ordinary(folder / PREFLIGHT)
    if not path.exists():
        return None
    pre = load(path)
    need(set(pre) == set(PRE_KEYS), "预检须分别覆盖主项、系数兼容和临界余量")
    for k, row in pre.items():
        need(isinstance(row, dict) and set(row) == {"verdict", "note"}
             and row["verdict"] in PRE_RESULT, f"预检 {k} 格式无效")
        nonempty(row, ("note",))
    return pre


def team_checks(folder, hashes, data, ordinary, read, load, sha):
    seen = {}
    body_keys = set()
    for rel in [PREFLIGHT, *ROLES.values()]:
        p = ordinary(folder / rel)
        if p.exists():
            need(p.is_file(), f"{rel} 须为普通文件")
            raw = read(p)
            key = norm(raw.decode("utf-8-sig"))
            need(key and key not in body_keys, f"{rel} 未填写或角色输出重复")
            body_keys.add(key)
            seen[rel] = sha(raw)
            need(rel not in hashes or hashes[rel] == seen[rel], f"{rel} 在读取间变动")
            hashes[rel] = seen[rel]
    need(len(set(seen.values())) == len(seen), "角色文件不可互抄/复用")
    pre = preflight_status(folder, ordinary, load)
    reports = {}
    for role, fields, extra in (("challenge", CH_FIELDS, ("attempt", "boundary", "delta")),
                                 ("value", VA_FIELDS, ("why", "deletion", "kill", "gap"))):
        rel = ROLES[role]
        if rel not in seen:
            continue
        review = load(folder / rel)
        need(set(review) == fields, f"{role} 审查字段不符；无额外批准字段")
        nonempty(review, ("author", *extra))
        need(norm(review["author"]), "审查者署名不能为空")
        need(review["plan_sha256"] == sha(read(folder / "plan.json"))
             and PREFLIGHT in seen and review["preflight_sha256"] == seen[PREFLIGHT],
             f"{role} 须引用冻结的本轮计划与预检指纹")
        if role == "challenge":
            need(review["verdict"] in PRE_RESULT, "反审裁决无效")
        else:
            need(review["vote"] in ("fund", "shelve", "uncertain")
                 and review["effect"] in ("whole", "part", "tool", "none", "unknown"),
                 "价值投票或效果无效")
        reports[role] = review
    if len(reports) == 2:
        need(norm(reports["challenge"]["author"]) != norm(reports["value"]["author"]),
             "反审和价值审查不能同一署名")
    missing = [name for name, rel in ROLES.items() if rel not in seen]
    included = all(ROLES[k] in data["evidence"] for k in ("target", "attack", "invent"))
    included = included and ROLES["replay"] in data["checks"] and ROLES["challenge"] in data["independent_review"]
    return pre, reports, missing, included


def assess(plan, data, folder, hashes, history, ordinary, read, load, sha, preview):
    added, budget = impact_ok(data, plan)
    p5 = check_p5(plan["p5"], data["p5"]) if has_p5(plan) else None
    need(data["action"] != "archive", "新协议直接 seal 保存证据；archive 仅属旧协议")
    pre, reports, missing, included = team_checks(folder, hashes, data, ordinary, read, load, sha)
    if plan["unlock"]:
        hashes["unlock.md"] = plan["unlock"]["sha256"]
    if added["new"]:
        need(math_key(plan["before"]) != math_key(added["after"]), "实得仍与旧界相同")
        for item in history.values():
            prev = item["decision"]
            need((math_key(prev["finding"]), math_key(prev["first_gap"])) !=
                 (math_key(data["finding"]), math_key(data["first_gap"])),
                 "此前已记录相同发现与首缺口，不能假报新增")
    original = {hashes[name] for name in data["evidence"] + data["checks"] + data["independent_review"]}
    earlier = {fingerprint for item in history.values() for fingerprint in item["hashes"].values()}
    reused = len(original & earlier)
    need(not (added["new"] and reused), "新材料与旧轮证据重复；只能按旧结果储备，不可假报新增")
    prepass = bool(pre and all(row["verdict"] == "pass" for row in pre.values()))
    complete = plan["team"] == "six" and not missing and included and prepass
    attack, value = reports.get("challenge", {}), reports.get("value", {})
    route, reason = "reassess", "缺独立角色、证据登记或三坑预检；不自动续投"
    allowed = ["review", "pause", "switch"]
    if attack.get("verdict") == "fail":
        route, reason, allowed = "retire", "独立反方否决该机制，保留反例", ["pause", "switch"]
    elif p5 and not p5["passed"]:
        route, allowed = "park", ["pause", "switch"]
        reason = ("P5 误差与正余量之比未严格下降" if p5["status"] == "bounded"
                  else f"P5 {p5['status']}，缺少通过检验的真实输入")
    elif not added["new"]:
        route, reason, allowed = "store", "没有实质增量，允许保存但不重复投入", ["pause", "switch"]
    elif plan["team"] == "solo" and not legacy_decision(plan):
        reason = "单人留证，可暂停、换轨或送复议。未完成独立审查，不发续票。"
    elif complete:
        if attack.get("verdict") != "pass" or value.get("gap") != plan["gap"]:
            reason = "反审未通过或价值审查识别的缺口不同，先复议"
        elif added["reach"] in ("endpoint", "total"):
            if value.get("effect") == "whole":
                route, reason, allowed = "review", "整体/终点候选仅送独立复核，脚本不批准证明", ["review"]
            else:
                reason = "独立价值票尚未辨认整体增益，先复议"
        elif plan["phase"] == "consume":
            reason = "本缺口的唯一传递票已经消耗；保留结果但不滚动续投"
        elif not legacy_decision(plan) and value["effect"] in {
                "piece": ("whole",), "aux": ("whole", "part"), "model": ("whole", "part", "tool")
        }[added["reach"]]:
            reason = f"盲评影响 {value['effect']} 高于申报范围 {added['reach']}，须核对范围后复议"
        elif value.get("vote") == "shelve":
            route, reason, allowed = "store", "独立价值审查建议储备", ["pause", "switch"]
        elif value.get("vote") != "fund":
            route, reason, allowed = "park", "独立价值尚不明确", ["pause", "switch"]
        elif added["reach"] == "piece" and value.get("effect") == "part":
            route, reason, allowed = "test", "可尝试一次固定、可证伪的分项传递", ["incubate", "review", "pause", "switch"]
        elif added["reach"] == "aux" and value.get("effect") == "tool":
            route, reason, allowed = "transfer", "工具只允许一次接回原目标的检验", ["incubate", "pause", "switch"]
        else:
            route, reason, allowed = "store", "反模型或孤立工具，尚未找到实质新用途", ["pause", "switch"]
    compatible = data["action"] in allowed
    need(preview or added["reach"] not in ("endpoint", "total") or route == "review",
         "整体/终点标签缺完整、通过的独立审查；请按实际所得范围重写")
    need(preview or compatible, f"封存动作 {data['action']} 不匹配 {route}；可选 {', '.join(allowed)}")
    eligible = route in ("test", "transfer") and compatible and data["action"] == "incubate"
    if eligible and has_p5(plan):
        nonempty(data, ("next_test",))
        need(math_key(data["next_test"]) != math_key(plan["test"]), "next_test 不得重复本轮检验")
    return dict(route=route, allowed=allowed, reason=reason, phase=plan["phase"], gap=plan["gap"],
                action_compatible=compatible, eligible_on_seal=eligible, ticket=eligible and not preview,
                complete=complete, missing_roles=missing, preflight_pass=prepass,
                preflight=({k:v["verdict"] for k,v in pre.items()} if pre else None), budget=budget,
                reused_evidence=reused, math_certified=False, **({"p5": p5} if p5 else {}))


def audit(history, active):
    decided = {key: item for key, item in history.items() if item.get("decision")}
    modern_count = sum("gate" in item for item in decided.values())
    return dict(sealed=len(decided), active=active, protocol2_sealed=modern_count,
                legacy_unrated=len(decided)-modern_count,
                scopes=dict(Counter(v["decision"]["scope"] for v in decided.values())),
                actions=dict(Counter(v["decision"]["action"] for v in decided.values())),
                routes=dict(Counter(v["gate"]["route"] for v in decided.values() if v.get("gate"))),
                gaps=len(grouped(history)), math_certified=False,
                note="只统计可读证据与封存判决，不裁定原始算术、作者身份或突破概率。")


def backtest(history, show_rows):
    rows = [dict(id=key, protocol=2, route=row["gate"]["route"], ticket=row["gate"]["ticket"])
            if row.get("gate") else dict(id=key, protocol=1, route="legacy_unrated", ticket=False)
            for key, row in history.items() if row.get("decision")]
    replayed = sum(r["protocol"] == 2 for r in rows)
    report = dict(sealed_records=len(rows), protocol2_receipts_replayed=replayed,
                  legacy_unrated=len(rows)-replayed,
                  independent_historical_benchmark="未建立（不搬用函数域 107 轮）",
                  math_certified=False)
    if show_rows:
        report["rows"] = rows
    return report


def stress(root, ordinary):
    probe = ordinary(root / "tests" / "test_protocol2.py")
    run = subprocess.run([sys.executable, "-I", "-B", str(probe), "--stress-json"],
                         cwd=root, capture_output=True, encoding="utf-8", timeout=180)
    need(run.returncode == 0, run.stderr or run.stdout or "协议压力测试未通过")
    return json.loads(run.stdout)
