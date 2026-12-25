"""Rank precedents without making a mathematical equivalence or priority judgment."""
from collections import Counter, defaultdict
from itertools import chain
import json
from math import log
from pathlib import Path
import re

import desk
import research
from tools import daily, intake
from tools.archive_rules import ordinary_path

ROOT = research.ROOT

# Expand vocabulary, never limit the usable vocabulary to this list.
ALIASES = [
    ("负部", "异号", "负项", "负贡献", "negative-part", "negative part", "negative terms"),
    ("舍正", "扔掉正项", "丢掉正项", "去掉正项", "正项扔掉", "舍弃正项", "丢掉同号",
     "dropping the positive terms", "discarding positive", "drop the positive"),
    ("合数", "非素数", "composite", "nonprime"),
    ("双合数", "两边合数", "两端合数", "两个合数", "two composite", "both composite"),
    ("相消", "抵消", "消去", "抵销", "cancellation", "cancel"),
    ("配对", "相配", "pairing", "summands"),
    ("双侧", "两端", "两边", "双端", "two-sided"),
    ("带号", "有号", "正负", "带符号", "signed"),
    ("净下界", "净收益", "净正", "净额", "正余量", "net lower bound"),
    ("绝对值", "绝对估计", "逐项取模", "absolute value", "absolute cost"),
    ("双粗", "两边都粗", "两端都粗", "双侧粗", "空组", "both rough"),
    ("标记", "小因子标签", "小因子标记", "小素因子", "small prime factor", "tagging"),
    ("双线性", "双线型", "二型和", "type ii", "type-ii", "type 2", "bilinear"),
    ("分布水平", "分布指数", "level of distribution"),
    ("反例", "零素对", "零素数对", "零配对", "反模型", "对手", "countermodel", "counterexample"),
    ("重配", "重赋权", "重新分配", "重新选权", "重加权", "reweight"),
    ("平方自由", "无平方因子", "平方因子自由", "squarefree", "square-free"),
    ("短除数", "短约数", "short divisor", "short-divisor"),
    ("对数权", "对数占比", "对数比例", "对数质量", "对数斜坡", "logarithmic weight"),
    ("互补除数", "除数互补", "互补约数", "互补因子", "complementary divisor"),
    ("一阶矩", "第一矩", "first moment", "first-moment"),
    ("四阶矩", "四次矩", "fourth moment"),
    ("半素数", "两个素数的乘积", "二因子", "两素因子", "semiprime"),
    ("三因子", "三素因子", "三个素因子", "three prime factors"),
    ("中心窗", "中央窗", "中央区间", "中间三分之一", "central interval"),
    ("几乎所有", "例外集", "几乎处处", "密度一", "almost all", "exceptional set"),
    ("正幂", "固定幂", "幂次大小", "fixed power"),
    ("主项", "主部", "主贡献", "main term"),
    ("素数对", "双素", "两素数", "一对素数", "prime pairs", "pair of primes"),
    ("余因子", "小乘子", "cofactor", "multiplier"),
    ("p+aq=n", "p+aq", "n=p+aq", "p+a q=n"),
    ("除数", "约数", "divisor"),
    ("平方根", "根号", "sqrt", "square root", "square-root", "半程"),
    ("截点", "截断", "cutoff", "truncation"),
    ("固定目标", "逐偶数", "逐个偶数", "固定偶数", "每个偶数", "pointwise", "fixed target"),
    ("最小因子", "最小素因子", "least prime factor", "minfac"),
    ("等差数列", "算术级数", "arithmetic progression"),
    ("最坏", "最差", "worst"),
    ("伸缩", "缩放", "伸缩群", "dilation", "同时乘", "模乘"),
    ("非平衡", "不平衡", "偏斜", "unbalanced"),
    ("eh", "elliott-halberstam", "elliott halberstam"),
    ("六次根", "六次方根", "1/6"), ("四次根", "四次方根", "四分之一次", "1/4"), ("五次根", "五次方根", "1/5"),
    ("n-p", "素数补数", "prime complement"),
    ("反射", "n-n", "reflection", "reflected"),
    ("反演", "反推", "inversion"), ("形状", "分解型", "因子结构"),
]
GROUPS = [*ALIASES, *research.GROUPS]
STOP = set("一个 有人 之前 这个 我们 能不 不能 还有 已经 这个 时候 一下 什么 有没 没有 做过 怎么 一路 新版 老版 那套 关于 有没有 有用 有无 能否 能把 还是 附近 同时 最后 问题 证明 方法 推出 研究 讨论 有的 是否 如果 the and for can has with this".split())
TOKEN = re.compile(r"[一-鿿]+|[a-z]{2,}(?:-\d+)?|\d{4}\.\d{4,5}(?:v\d+)?|\d+(?:\.\d+)?(?:/\d+|\+\d+(?:\.\d+)?)|#\d+|\d{3,}|[μλζνωθπ]")
KINDS = ("总账", "成果", "反例", "笔记", "文献", "增量", "研究台", "脑洞", "讨论", "原文", "题录")
LOCAL_KINDS = ("成果", "反例", "笔记", "文献", "脑洞")
CLEAN = re.compile(r"[\x00-\x1f\x7f-\x9f]+")
URL = re.compile(r"https?://[^\s<)>\]，。；、]+")


def fold(s):
    s = research.normalize(s)
    if r"\frac" in s:
        s = re.sub(r"\\frac\s*\{(\d+)\}\s*\{(\d+)\}", r"\1/\2", s)
    return re.sub(r" ?([+\-=/]) ?", r"\1", s)


def features(query):
    q = fold(query)
    tokens = set()
    for w in TOKEN.findall(q):
        if "\u4e00" <= w[0] <= "\u9fff":
            tokens.update(w[j:j+2] for j in range(len(w)-1))
        else:
            tokens.add(w)
    terms = {}
    for aliases in GROUPS:
        if any(a in tokens or (len(a) > 2 and a in q) for a in aliases):
            key = next((k for k in terms if set(terms[k]).intersection(aliases)), aliases[0])
            terms[key] = tuple(dict.fromkeys((*terms.get(key, ()), *aliases)))
    # A matched Chinese expression already accounts for its internal bigrams.
    # Counting them again would strongly favour Chinese over translated hits.
    covered = {a for group in terms.values() for a in group}
    for w in sorted(tokens - STOP - covered):
        if re.fullmatch("[一-鿿]{2}", w) and any(w in a for a in covered):
            continue
        terms.setdefault(w, (w,))
    return terms


def documents(records, updates, include_archive=False):
    """Always read the current project tree, even on machines without a snapshot."""
    for key, row in records.items():
        yield "总账", key, key + " " + row["idea"], " ".join(row[s] for s in ("status", "reason", "evidence"))
    for area in research.SECTIONS:
        for path, data in research.documents(ROOT / area, include_archive=include_archive):
            if Path(path).name == "README.md" and not (area == "studies" and path.count("/") == 2):
                continue
            if area == "studies":
                kind = "成果"
            elif area == "references":
                kind = "文献"
            elif area == "obstructions":
                kind = "反例"
            elif path.startswith("notes/ideas/"):
                kind = "脑洞"
            else:
                kind = "笔记"
            s = data.decode("utf-8-sig")
            yield kind, path, s.split("\n", 1)[0].lstrip("# "), s
    for name in research.ROOT_DOCS:
        path = ROOT / name
        if path.is_file() and not research.is_link(path):
            yield "笔记", name, name, path.read_text("utf-8-sig")
    for item in desk.load_tasks():
        yield ("研究台", item["id"], item["topic"] + " " + item["id"],
               " ".join([item["checked"], item["status"], item["module"], *item["related"]]))
    for row in updates:
        if "id" in row:
            # A card can cover several sources. Attach only lines citing this version.
            cited = [line for line in (ROOT / row["card"]).read_text("utf-8-sig").splitlines()
                     if row["url"] in line]
            body = " ".join([row["authors"], row["scope"], row["delta"],
                             *[k + " " + v for k, v in row["impact"].items()],
                             row["url"], *row["aliases"], row["card"], *cited])
            title = row["title"] + " " + row["id"]
            if row["id"].startswith("forum:"):
                title += " #" + row["id"].split(":")[1].split("@")[0]
            yield "增量", row["id"], title, body


def public_snapshots():
    home = intake.HOME
    if not home.is_dir():
        return []
    if home.absolute().is_relative_to(ROOT.absolute()):
        if not ordinary_path(home, ROOT):
            raise ValueError("资料目录不能是链接")
    elif research.is_link(home):
        raise ValueError("资料目录不能是链接")
    bases = sorted((d for d in home.glob("????-??-??") if d.is_dir()
                    and re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.name)), reverse=True)
    for base in bases:
        for d in (base, base / "discussions", base / "reflection-search"):
            if not ordinary_path(d, home):
                raise ValueError("快照目录不能是链接")
            if d.is_dir() and any(research.is_link(f) for f in d.iterdir()):
                raise ValueError("快照包含链接，已停止读取")
    return bases


def catalogue(base):
    # Only the identifiers and titles in public query responses. Never read archives.
    for prefix, site in (("a", "arxiv"), ("h", "hexagon"), ("z", "zenodo")):
        files = [base / (site + ".json"), *sorted(
            f for f in (base / "reflection-search").glob("*.json") if re.fullmatch(prefix+r"\d+", f.stem))]
        for file in files:
            if not file.is_file():
                continue
            rows = json.loads(file.read_text("utf-8"))["entries" if file.parent == base else "results"]
            for key, title, *_ in rows:
                raw = str(key)
                if site == "arxiv":
                    code = re.sub(r"^(?:https?://arxiv\.org/abs/|arXiv:)", "", raw)
                    if not re.fullmatch(r"(?:\d{4}\.\d{4,5}|[a-z.-]+/\d{7})(?:v\d+)?", code):
                        continue
                    url = "https://arxiv.org/abs/" + code
                elif site == "hexagon" and re.fullmatch(r"/\d{4}\.\d{4,5}v\d+", raw):
                    url = "https://hexagonmath.org" + raw
                elif site == "zenodo" and raw.isdigit():
                    url = "https://zenodo.org/records/" + raw
                else:
                    continue
                yield title.removeprefix("Open "), url, url


def snapshot_rows(bases, warnings):
    # Incremental snapshots can be partial. Keep the newest occurrence of each
    # message, page or version, without losing older non-overlapping sources.
    seen = set()
    for base in bases:
        for kind, rows in (("讨论", intake.discussions(base)), ("原文", intake.papers(base, None)),
                           ("题录", catalogue(base))):
            try:
                for title, url, body in rows:
                    if kind == "讨论":
                        if not re.fullmatch(r"https://github\.com/CGandGameEngineLearner/goldbach-proofs/discussions/\d+(?:#discussioncomment-\d+)?", url):
                            continue
                    elif not re.fullmatch(r"https://(?:arxiv\.org|hexagonmath\.org|zenodo\.org|bibliotekanauki\.pl)/\S+", url):
                        continue
                    if (kind, url) not in seen:
                        seen.add((kind, url))
                        yield kind, url, title, body
            except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
                warnings.append(f"{base.name} {kind} 读取不完整 ({type(exc).__name__})")


def passages(body):
    start, lines, length = 1, [], 0
    for no, line in enumerate(body.splitlines(), 1):
        for pos in range(0, len(line), 800):
            if length >= 550:
                yield start, " ".join(lines)
                lines, length = [], 0
            if not lines:
                start = no
            lines.append(line[pos:pos+800])
            length += len(lines[-1])
    if lines:
        yield start, " ".join(lines)


def literal(word):
    escaped = re.escape(word)
    if re.fullmatch("[a-z]{1,3}", word):
        return r"(?<![a-z])" + escaped + r"(?![a-z])"
    # Distinguish 5/8 from 15/8, 1+1 from 1+1.9 and SV-57 from SV-570.
    if word[0].isdigit():
        escaped = r"(?<!\d)(?<!\d\.)" + escaped
    if word[-1].isdigit():
        escaped += r"(?!\d|\.\d)"
    return escaped


def rank(query, rows, limit):
    terms = features(query)
    if not terms or len(terms) > 75:
        raise ValueError("请输入较短的数学问题或术语")
    aliases = {a: k for k, group in terms.items() for a in group}
    # Literal matches for Chinese substrings and formulae, whole short Latin words.
    parts = [literal(a) for a in sorted(aliases, key=lambda x: (-len(x), x))]
    pattern = re.compile("|".join(parts))
    def hits(text):
        return {aliases[m[0]] for m in pattern.finditer(fold(text))}
    candidates = defaultdict(list)
    freq, counts = Counter(), Counter()
    for kind, key, title, body in rows:
        counts[kind] += 1
        heading = hits(title)
        if kind in ("增量", "原文", "题录"):
            # A card often cites v1 and v2 together. Prefer the requested ID.
            heading.update(hits(key.replace("@v", "v")))
        found = []
        seen = set(heading)
        found_lines = passages(body) if body.strip() else [(1, "")]
        for line, s in found_lines:
            match = hits(s)
            if match or (heading and not found):
                found.append((line, s, match))
                seen.update(match)
        freq.update((kind, w) for w in seen)
        if found:
            candidates[kind].append((key, title, heading, found))
    results = {}
    for kind, docs in candidates.items():
        weights = {w: (1 + log((counts[kind]+1)/(freq[kind,w]+1))) *
                   (1.4 if len(terms[w]) > 1 else 1) for w in terms}
        def score(keys):
            return sum(weights[k] for k in sorted(keys))
        items = []
        for key, title, head, found in docs:
            line, s, match = max(found, key=lambda x: (score(x[2] | head), score(x[2])))
            combined = head | match
            if len(combined) < min(2, len(terms)) and not any(
                    len(k) > 3 or any(ch.isdigit() for ch in k) for k in combined):
                continue
            best = max(sorted(match), key=weights.get, default="")
            matches = [p for w in terms.get(best, ()) if (p := s.casefold().find(w)) >= 0]
            pos = max(0, min(matches, default=0)-62)
            snippet = CLEAN.sub(" ", s[pos:pos+185])
            items.append((score(combined)+0.35*score(head), key, dict(
                title=CLEAN.sub(" ", title)[:140], source=key, start=line, match=sorted(combined),
                excerpt=snippet, links=URL.findall(s) if kind in LOCAL_KINDS else [])))
        # One result slot per thread / paper, but preserve exact reply and page URLs.
        groups = {}
        for _, key, row in sorted(items, key=lambda x: (-x[0], x[1])):
            group = key.partition("#")[0] if kind in ("讨论", "原文") else key
            if group not in groups and len(groups) < limit:
                groups[group] = row
            elif group in groups:
                other = groups[group].setdefault("also", [])
                if len(other) < 3:
                    other.append(key)
        results[kind] = list(groups.values())
    return dict(coverage=dict(counts), concepts=list(terms), results=results)


def connect_sources(result, records):
    """Attach explicit citations only. Do not conflate a citation with a match."""
    reverse = defaultdict(list)
    for key, record in records.items():
        for path in record["refs"]:
            reverse[path].append(key)
    for kind in LOCAL_KINDS:
        for row in result["results"].get(kind, []):
            path = row["source"]
            row["records"] = reverse[path]
            # A strong title hit can have no hyperlinks in the winning passage.
            # Preserve other citations separately, including revisions/corrections.
            urls = URL.findall(research.local_file(path).read_text("utf-8-sig"))
            row["links"] = list(dict.fromkeys(row["links"]))
            row["cited"] = [u for u in dict.fromkeys(urls) if u not in row["links"]]
    tasks = {r["source"]: r for r in result["results"].get("研究台", [])}
    if tasks:
        for path, data in research.documents(ROOT / "references"):
            for n, line in enumerate(data.decode("utf-8-sig").splitlines(), 1):
                if "/discussions/" not in line:
                    continue
                links = URL.findall(line)
                for url in links:
                    task = url.rsplit("/", 1)[-1]
                    if task in tasks:
                        tasks[task].setdefault("citations", []).append(dict(
                            path=path, line=n, replies=[u for u in links if "/discussions/" in u]))


def lookup(query, records, limit, repo_only=False, include_archive=False):
    warnings = []
    bases = [] if repo_only else public_snapshots()
    _, updates, index, _ = daily.load()
    rows = chain(documents(records, updates, include_archive=include_archive), snapshot_rows(bases, warnings))
    result = rank(query, rows, limit)
    if not repo_only:
        if not bases:
            warnings.append("仅查主仓；未检测到可选本机快照")
        else:
            for kind in ("讨论", "原文", "题录"):
                if not result["coverage"].get(kind):
                    warnings.append(f"没有可查的{kind}快照")
    result["snapshots"] = [b.name for b in bases]
    result["warnings"] = warnings
    connect_sources(result, records)
    for row in result["results"].get("增量", []):
        entry = index[row["source"]]
        row.update({key: entry[key] for key in ("card", "previous", "aliases", "depth", "event")})
        row["links"] = [entry["url"]]
        row["successors"] = [r["id"] for r in updates if r.get("previous") in (entry["id"], *entry["aliases"])]
    for row in result["results"].get("总账", []):
        record = records[row["source"]]
        row["refs"] = record["refs"]
        row["status"] = record["status"]
    result["scope"] = "相近材料，按词语和公式排序。请核对量词、算术输入和第一条未证估计。不能据此判定重复或首创。"
    return result


def display(result):
    print(result["scope"])
    print("已查", "  ".join(f"{k} {v}" for k, v in result["coverage"].items()))
    if result["snapshots"]:
        print("本机公开快照", *result["snapshots"], "题录只查标题，原文只查已索引页。未联网。")
    for warning in result["warnings"]:
        print("注意", warning)
    for kind in KINDS:
        for row in result["results"].get(kind, []):
            print(f"\n[{kind}] {row['title']}")
            if kind in LOCAL_KINDS:
                print(row["source"], f"段落起始行 {row['start']}", *row["records"])
            elif kind == "增量":
                print(row["event"], row["depth"], row["card"])
                if row["previous"] or row["successors"]:
                    print("版本", " → ".join(filter(None, [row["previous"], row["source"], *row["successors"]])))
            elif kind == "总账":
                print(row["status"], *row["refs"][:1])
            else:
                print(row["source"])
            if kind != "题录":
                print(row["excerpt"])
            for link in row["links"][:5]:
                print(link)
            if row.get("cited") and not row["links"]:
                print("同文引用", *row["cited"][:3])
            for citation in row.get("citations", [])[:3]:
                print("同处引用", citation["path"], citation["line"], *citation["replies"])
            if row.get("also"):
                print("同来源另见", *row["also"])
