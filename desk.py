"""Locate related public Goldbach questions. Networking requires one explicit --live ID."""
import argparse
from datetime import date
import gzip
import json
from pathlib import Path
import re
import sys
from urllib.request import build_opener, HTTPRedirectHandler, Request

BASE = "https://www.goldbach.tech/api/v1/tasks/"
ROOT = Path(__file__).resolve().parent


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def lookup(task):
    request = Request(BASE + task, headers={"Accept-Encoding": "gzip"})
    with build_opener(NoRedirect).open(request, timeout=20) as response:
        if response.headers.get("Content-Encoding", "").lower() == "gzip":
            with gzip.GzipFile(fileobj=response) as stream:
                raw = stream.read(2_000_001)
        else:
            raw = response.read(2_000_001)
    if len(raw) > 2_000_000:
        raise ValueError("public task exceeds the response size limit")
    result = json.loads(raw)
    if not isinstance(result, dict) or result.get("id") != task:
        raise ValueError("public response did not match the selected ID")
    return {k: result.get(k) for k in ("id", "desk", "route_id", "module", "status",
            "closed_reason", "depends_on", "imports", "statement", "statement_sha256")}


def load_tasks():
    ids = {json.loads(line)["id"] for line in
           (ROOT / "ledger/records.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()}
    rows = json.loads((ROOT / "ledger/desk.json").read_text(encoding="utf-8"))
    known = {row["id"] for row in rows}
    if len(known) != len(rows) or not known:
        raise ValueError("empty or duplicate desk IDs")
    for row in rows:
        date.fromisoformat(row["checked"])
        deps = set(row["dependencies_in_selection"])
        if (not re.fullmatch(r"L-[A-Za-z0-9-]+", row["id"])
                or not row["related"] or not set(row["related"]) <= ids
                or not deps <= known or len(deps) > row["dependency_count"]):
            raise ValueError("invalid desk references")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="?", default="", help="record ID, public ID, topic or route")
    parser.add_argument("--live", action="store_true", help="fetch one exact public ID over HTTPS")
    args = parser.parse_args()
    rows = load_tasks()
    if args.live:
        if not re.fullmatch(r"L-[A-Za-z0-9-]{1,200}", args.query):
            parser.error("--live requires an exact public task ID")
        current = lookup(args.query)
        old = next((row for row in rows if row["id"] == args.query), None)
        if old:
            current["snapshot_date"] = old["checked"]
            current["changed_fields"] = [key for key in ("status", "route_id", "module", "desk")
                                         if current[key] != old[key]]
            if len(current.get("depends_on") or []) != old["dependency_count"]:
                current["changed_fields"].append("dependency_count")
        print(json.dumps(current, ensure_ascii=False, indent=2))
        return
    matched = False
    for row in rows:
        fields = [row[k] for k in ("id", "topic", "route_id")] + row["related"]
        if any(args.query.casefold() in field.casefold() for field in fields):
            print(row["checked"], row["status"], row["topic"], ", ".join(row["related"]))
            print(BASE + row["id"])
            matched = True
    if not matched:
        print("当前对照表未收录。完整题库请查主站。")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"Desk lookup failed ({type(exc).__name__}). No snapshot was changed.")
