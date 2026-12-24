"""Read-only search of local Goldbach reference snapshots. No network or extraction."""
import argparse
import csv
import unicodedata
import json
from pathlib import Path
import re
from zipfile import ZipFile

HOME = Path(__file__).resolve().parents[1] / ".local" / "intake"
TEXT = {".md", ".txt", ".tex", ".py", ".lean", ".bib", ".csv", ".tsv", ".json", ".jsonl"}


def discussions(base):
    seen = set()
    for page in sorted((base / "discussions").glob("page-*.json")):
        for thread in json.loads(page.read_text("utf-8"))["nodes"]:
            seen.add(thread["number"])
            title = f"#{thread['number']} {thread['title']}"
            yield title, thread["url"], thread["body"]
            for comment in thread["comments"]:
                for item in [comment, *comment["replies"]]:
                    yield title, item["url"], item["body"]

    extra = base / "reflection-search"
    snapshot = extra / "gh_latest.json"
    if snapshot.is_file():
        for number, title in json.loads(snapshot.read_text("utf-8")):
            if not number.isdigit() or int(number) in seen:
                continue
            path = extra / f"gh{number}.txt"
            if path.is_file():
                yield (f"#{number} {title}",
                       f"https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/{number}",
                       path.read_text("utf-8"))


def papers(base, path_filter):
    folder = base / "reflection-search"
    index = folder / "papers.tsv"
    if not index.is_file():
        return
    # Some PDF fonts encode a glyph as a form feed. Use verified page lengths.
    lengths = json.loads((folder / "page-lengths.json").read_text("utf-8"))
    with index.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            name = row["pdf"]
            if path_filter and path_filter.casefold() not in name.casefold():
                continue
            if not re.fullmatch(r"[A-Za-z0-9._-]+\.pdf", name):
                raise ValueError("Unexpected paper name in index")
            file = folder / name
            raw = file.with_suffix(".txt").read_bytes().decode("utf-8").replace("\r\n", "\n")
            pages = lengths[file.stem]
            if len(pages) != int(row["pages"]) or sum(pages) + len(pages) - 1 != len(raw):
                raise ValueError(f"Stale page index for {name}")
            pos = 0
            for page, size in enumerate(pages, 1):
                end = pos + size
                if page < len(pages) and raw[end:end + 1] != "\f":
                    raise ValueError(f"Invalid page boundary for {name}")
                title = f'{name} p.{page} [{row["category"]}] {row["author_key"]} · {row["title"]}'
                body = " ".join(unicodedata.normalize("NFKC", raw[pos:end]).split())
                yield title, f'{row["source_url"]}#page={page}', body
                pos = end + 1


def materials(base, args):
    if args.scope == "papers":
        yield from papers(base, args.path)
        return
    if args.scope == "forum":
        yield from discussions(base)
        return
    if args.scope == "paths":
        with (base / "files.jsonl").open(encoding="utf-8") as rows:
            for row in rows:
                _, _, root, path, key = json.loads(row)
                yield root + "/" + path, "local-sources.zip → " + key, ""
        return
    archive = {"github": "github-citations.zip", "local": "local-sources.zip",
               "internal": "internal-org.zip"}[args.scope]
    with ZipFile(base / archive) as z:
        for item in z.infolist():
            if Path(item.filename).suffix.lower() not in TEXT:
                continue
            if args.path and args.path.casefold() not in item.filename.casefold():
                continue
            with z.open(item) as f:
                yield item.filename, archive, f.read().decode("utf-8", "replace")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scope", choices=["forum", "papers", "paths", "local", "github", "internal"])
    p.add_argument("terms", nargs="+", help="All terms must match one message/file")
    p.add_argument("--date", help="Snapshot date YYYY-MM-DD (default latest)")
    p.add_argument("--path", help="Restrict the archive path or paper filename")
    p.add_argument("-n", type=int, default=10)
    args = p.parse_args()
    dirs = sorted(d for d in HOME.glob("????-??-??") if d.is_dir() and
                  (not args.date or d.name == args.date))
    if not dirs:
        p.error("No local snapshot for this date")
    base = dirs[-1]
    cnt = 0
    terms = [t.casefold() for t in args.terms]
    for title, source, body in materials(base, args):
        haystack = (title + "\n" + body).casefold()
        if not all(t in haystack for t in terms):
            continue
        pos = max(0, body.casefold().find(terms[-1]))
        sample = re.sub(r"\s+", " ", body[max(0, pos-70):pos+180])
        print(title, source, sample, sep="\n")
        cnt += 1
        if cnt >= args.n:
            break
    print(f"{base.name} | {cnt} hit(s) shown, limit {args.n}")


if __name__ == "__main__":
    main()
