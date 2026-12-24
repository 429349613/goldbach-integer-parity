"""Run team.py against two disposable Git clones and a file-only remote."""
import json
import os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
GAP = "g-monochrome-lower"
OTHER = "g-joint-adversary"
APPROACH = "Inspect the diagonal terms separately"
PROGRESS = "Checked the first two cases"


@unittest.skipUnless(shutil.which("git"), "Git is required for the two-clone tests")
class TeamGitTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        base = Path(directory.name)
        # Do not inherit repository overrides, URL rewrites, hooks or credentials.
        keep = ("PATH", "PATHEXT", "SystemRoot", "ComSpec", "WINDIR", "LANG", "LC_ALL")
        self.env = {k: os.environ[k] for k in keep if k in os.environ}
        self.env.update(HOME=str(base), USERPROFILE=str(base),
                        TEMP=str(base), TMP=str(base), TMPDIR=str(base),
                        GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                        GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0",
                        GIT_AUTHOR_NAME="Fixture", GIT_COMMITTER_NAME="Fixture",
                        GIT_AUTHOR_EMAIL="fixture@example.invalid",
                        GIT_COMMITTER_EMAIL="fixture@example.invalid")
        self.remote = base / "origin.git"
        self.alice = base / "alice"
        self.bob = base / "bob"
        self.git(base, "init", "--bare", "-b", "main", str(self.remote))
        self.git(base, "clone", str(self.remote), str(self.alice))
        for src in [ROOT / "team.py", ROOT / "ledger/records.jsonl"]:
            dest = self.alice / src.relative_to(ROOT)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)
        (self.alice / "team/gaps").mkdir(parents=True)
        for key in (GAP, OTHER):
            data = dict(id=key, title=key, target="Test "+key, baseline="None", test="Trial",
                        stop="Failure", records=[], evidence=[], status="open", owner="",
                        approach="", progress="", next="", updated="")
            (self.alice / "team/gaps" / (key+".json")).write_text(json.dumps(data), encoding="utf-8")
        self.git(self.alice, "add", ".")
        self.git(self.alice, "commit", "-m", "Unclaimed cards")
        self.git(self.alice, "push", "-u", "origin", "main")
        self.main = self.git(self.remote, "rev-parse", "main")
        self.git(base, "clone", str(self.remote), str(self.bob))

    def command(self, repo, *args, ok=True):
        result = subprocess.run(args, cwd=repo, env=self.env, capture_output=True,
                                encoding="utf-8", errors="replace", timeout=30)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode == 0, ok, f"{args!r}\n{output}")
        self.assertNotIn("Traceback (most recent call last)", output)
        return result.stdout.strip()

    def git(self, repo, *args):
        return self.command(repo, "git", *args)

    def team(self, repo, *args, ok=True):
        return self.command(repo, sys.executable, "-I", "-B", "team.py", *args, ok=ok)

    def claim(self, repo, owner, gap=GAP, ok=True):
        return self.team(repo, "claim", gap, "--owner", owner, "--approach", APPROACH,
                         "--next", "Check boundary cases", "--publish", ok=ok)

    def update(self, owner, ok=True):
        return self.team(self.alice, "update", GAP, "--owner", owner, "--progress", PROGRESS,
                         "--next", "Repeat with larger samples", "--publish", ok=ok)

    def assert_published(self, repo, gap, owner, message):
        branch = f"work/{gap}"
        card = f"team/gaps/{gap}.json"
        self.assertEqual(self.git(repo, "branch", "--show-current"), branch)
        self.assertEqual(self.git(repo, "rev-parse", "HEAD"), self.git(self.remote, "rev-parse", branch))
        self.assertEqual(self.git(self.remote, "rev-parse", "main"), self.main)
        self.assertEqual(self.git(self.remote, "diff", "--name-only", "main", branch), card)
        content = self.git(self.remote, "show", f"{branch}:{card}")
        self.assertIn(owner, content)
        self.assertIn(message, content)
        self.assertEqual(self.git(repo, "status", "--porcelain"), "")

    def snapshot(self, repo):
        return (self.git(repo, "branch", "--show-current"), self.git(repo, "rev-parse", "HEAD"),
                self.git(repo, "status", "--porcelain"), self.git(self.remote, "show-ref"),
                (repo / f"team/gaps/{GAP}.json").read_bytes())

    def test_sync_reads_work_without_switching_or_merging(self):
        self.claim(self.alice, "Alice")
        self.assert_published(self.alice, GAP, "Alice", APPROACH)
        before = self.snapshot(self.bob)
        report = self.team(self.bob, "sync")
        self.assertIn("Alice", report)
        self.assertIn(APPROACH, report)
        self.assertEqual(self.git(self.bob, "rev-parse", f"origin/work/{GAP}"),
                         self.git(self.alice, "rev-parse", "HEAD"))
        self.assertEqual(self.snapshot(self.bob), before)

    def test_stale_clone_cannot_replace_claim_but_can_take_another_gap(self):
        self.claim(self.alice, "Alice")
        before = self.snapshot(self.bob)
        self.claim(self.bob, "Bob", ok=False)
        self.assertEqual(self.snapshot(self.bob), before)
        self.claim(self.bob, "Bob", OTHER)
        self.assert_published(self.alice, GAP, "Alice", APPROACH)
        self.assert_published(self.bob, OTHER, "Bob", APPROACH)

    def test_concurrent_claim_has_one_winner(self):
        def submit(repo, owner):
            result = subprocess.run(
                [sys.executable, "-I", "-B", "team.py", "claim", GAP,
                 "--owner", owner, "--approach", APPROACH, "--next", "Check", "--publish"],
                cwd=repo, env=self.env, capture_output=True, timeout=45)
            return result.returncode
        with ThreadPoolExecutor(max_workers=2) as pool:
            rc = list(pool.map(submit, [self.alice,self.bob], ["Alice","Bob"]))
        self.assertEqual(rc.count(0), 1)
        card = json.loads(self.git(self.remote,"show",f"work/{GAP}:team/gaps/{GAP}.json"))
        self.assertEqual(card["owner"], ("Alice","Bob")[rc.index(0)])

    def test_sync_reports_incoming_revision_once_merged(self):
        folder = self.alice / "references/updates/2026-12-24"
        folder.mkdir(parents=True)
        (folder / "hexagon-2612.00001@v2.json").write_text(json.dumps(
            dict(id="hexagon:2612.00001@v2", event="revision", impact={GAP:"test"})),encoding="utf-8")
        self.git(self.alice, "add", "references")
        self.git(self.alice, "commit", "-m", "Revision fixture")
        self.git(self.alice, "push", "origin", "main")
        self.assertIn("hexagon:2612.00001@v2",self.team(self.bob, "sync"))
        self.git(self.bob, "merge", "--ff-only", "origin/main")
        self.assertNotIn("hexagon:2612.00001@v2",self.team(self.bob,"sync"))
        self.git(self.bob, "switch", "-c", "local-change")
        path = self.bob / "references/updates/2026-12-24/hexagon-2612.00001@v2.json"
        path.write_text("{}",encoding="utf-8")
        self.git(self.bob, "commit", "-am", "Local conflict fixture")
        self.assertIn("两端内容不一致", self.team(self.bob, "sync"))

    def test_only_owner_can_update(self):
        self.claim(self.alice, "Alice")
        before = self.snapshot(self.alice)
        self.update("Bob", ok=False)
        self.assertEqual(self.snapshot(self.alice), before)
        self.update("Alice")
        self.assert_published(self.alice, GAP, "Alice", PROGRESS)

    def test_old_session_cannot_resurrect_deleted_branch(self):
        self.claim(self.alice, "Alice")
        self.git(self.remote, "update-ref", "-d", f"refs/heads/work/{GAP}")
        before = self.snapshot(self.alice)
        self.update("Alice", ok=False)
        self.assertEqual(self.snapshot(self.alice), before)
        self.claim(self.bob, "Bob")
        self.update("Alice", ok=False)
        self.assert_published(self.bob, GAP, "Bob", APPROACH)

    def test_reopen_ignores_old_claim_and_redacts_author(self):
        self.claim(self.alice, "Alice")
        brief = self.team(self.alice, "brief", GAP, "--independent")
        self.assertNotIn("Alice", brief)
        self.assertNotIn(APPROACH, brief)
        path = self.bob / "team/gaps" / (GAP+".json")
        data = json.loads(path.read_text(encoding="utf-8"))
        data["generation"] = 1
        path.write_text(json.dumps(data),encoding="utf-8")
        self.git(self.bob, "commit", "-am", "Reopen fixture")
        self.git(self.bob, "push", "origin", "main")
        self.assertIn("stale",self.team(self.bob, "sync"))
        self.update("Alice", ok=False)

    def test_duplicate_goal_and_preview(self):
        before = self.snapshot(self.alice)
        self.team(self.alice, "claim", GAP, "--owner", "Alice", "--approach", APPROACH, "--next", "check")
        self.assertEqual(self.snapshot(self.alice), before)
        card = self.alice / "team/gaps" / (GAP+".json")
        doc = json.loads(card.read_text(encoding="utf-8"))
        doc["target"] = "TeSt    " + OTHER
        card.write_text(json.dumps(doc), encoding="utf-8")
        self.team(self.alice, "check", ok=False)

    def test_publish_rejects_dirty_worktree_and_staged_work(self):
        ledger = self.alice / "ledger/records.jsonl"
        original = ledger.read_bytes()
        ledger.write_bytes(original + b"\n")
        before = self.snapshot(self.alice)
        self.claim(self.alice, "Alice", ok=False)
        self.assertEqual(self.snapshot(self.alice), before)
        self.assertEqual(ledger.read_bytes(), original + b"\n")
        ledger.write_bytes(original)
        self.claim(self.alice, "Alice")
        ledger.write_bytes(original + b"\n")
        self.git(self.alice, "add", "ledger/records.jsonl")
        before = self.snapshot(self.alice)
        self.update("Alice", ok=False)
        self.assertEqual(self.snapshot(self.alice), before)
        self.assertEqual(ledger.read_bytes(), original + b"\n")


if __name__ == "__main__":
    unittest.main()
