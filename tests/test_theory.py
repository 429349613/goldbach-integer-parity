"""Behavior tests for the local integer research handoff and finite certificates."""
import hashlib
import json
from math import isqrt
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SKILL = ROOT / ".agents" / "skills" / "integer-goldbach-parity"


class HandoffTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "desk"
        self.root.mkdir()
        for name in ("research.py", "theory.py", "theory_protocol.py"):
            (self.root / name).write_bytes((ROOT / name).read_bytes())
        self.ledger = self.root / "ledger" / "records.jsonl"
        self.ledger.parent.mkdir()
        self.record = dict(id="SV-01", status="test", idea="old idea",
                           reason="private judgement", evidence="example", refs=[])
        self.ledger.write_text(json.dumps(self.record) + "\n", encoding="utf-8")
        self.begin = ("begin", "--track", "structure", "--claim", "new claim",
                      "--test", "new model", "--step", "identity", "--stop", "counterexample",
                      "--gap", "new-gap", "--lever", "fresh input", "--before", "old bound",
                      "--win", "strict gain", "--forbidden-ops", "cutoff tuning", "--p5", "direct")
        self.work = self.root / ".local" / "theory" / "Z0001"
        self.fields = dict(scope="finite", action="switch", finding="labelled answer", keep="identity",
                           first_gap="uniform estimate", next_test="new object", evidence=["proof.md"],
                           desk="offline test", arxiv="offline test", hexagon="offline test",
                           records=["SV-01"], checks=[], independent_review=[], lean=[])

    def run_cmd(self, *args, ok=True):
        res = subprocess.run([sys.executable, "-I", "-B", str(self.root / "theory.py"), *args],
                             capture_output=True, encoding="utf-8", cwd=self.root.parent, timeout=10)
        self.assertEqual(res.returncode == 0, ok, res.stderr + res.stdout)
        if ok:
            return json.loads(res.stdout)

    def fill(self, **changes):
        (self.work / "decision.json").write_text(json.dumps(self.fields | changes), encoding="utf-8")

    def legacy_plan(self):
        # The live CLI must not create a fresh protocol 1 plan.
        self.work.mkdir(parents=True)
        plan = dict(id="Z0001", previous=None, ledger=hashlib.sha256(self.ledger.read_bytes()).hexdigest(),
                    track="structure", claim="sample claim", step="identity",
                    test="held-out model", stop="counterexample")
        path = self.work / "plan.json"
        path.write_text(json.dumps(plan), encoding="utf-8")
        (self.work / "plan.sha256").write_text(hashlib.sha256(path.read_bytes()).hexdigest(), encoding="ascii")
        self.fill(**{k: [] if isinstance(v, list) else "" for k, v in self.fields.items()})

    def prepare(self):
        self.legacy_plan()
        (self.work / "proof.md").write_text("exact test evidence", encoding="utf-8")
        self.fill()

    def test_status_and_sealing_are_ledger_read_only(self):
        before = self.ledger.read_bytes()
        status = self.run_cmd("status")
        self.assertNotIn("private judgement", str(status))
        self.assertFalse((self.root / ".local").exists())
        self.prepare()
        self.run_cmd(*self.begin, ok=False)
        current = self.run_cmd("status")["active"]
        self.assertEqual(current["draft"], "started")
        self.assertEqual(current["plan"]["step"], "identity")
        self.run_cmd("seal", "Z0001")
        self.run_cmd("seal", "Z0001", ok=False)
        self.assertNotIn("labelled answer", str(self.run_cmd("status")))
        self.assertIn("labelled answer", str(self.run_cmd("status", "--detail")))
        self.assertEqual(self.ledger.read_bytes(), before)
        self.assertEqual(self.run_cmd(*self.begin)["active"], "Z0002")
        successor = self.run_cmd("status")["active"]["plan"]
        self.assertEqual(successor["protocol"], 2)
        self.assertEqual(successor["previous"], hashlib.sha256((self.work / "seal.json").read_bytes()).hexdigest())
        (self.work / "proof.md").write_text("changed evidence", encoding="utf-8")
        self.run_cmd("status", ok=False)

    def test_unfinished_and_lost_seal(self):
        self.legacy_plan()
        self.run_cmd("seal", "Z0001", ok=False)
        self.fill()
        self.run_cmd("seal", "Z0001", ok=False)
        (self.work / "proof.md").write_text("witness", encoding="utf-8")
        self.run_cmd("seal", "Z0001")
        (self.work / "seal.json").rename(self.work / "lost.json")
        self.run_cmd("status", ok=False)

    def test_legacy_scope_and_source_fields_are_unchanged(self):
        self.legacy_plan()
        draft = json.loads((self.work / "decision.json").read_text(encoding="utf-8"))
        self.assertEqual(set(draft), set(self.fields))
        (self.work / "proof.md").write_text("v1 fixture", encoding="utf-8")
        for fields in (dict(scope="order"), dict(scope="estimate"), dict(scope="construction"),
                       dict(zenodo="offline", forum="offline", github="offline")):
            with self.subTest(fields=fields):
                self.fill(**fields)
                self.run_cmd("seal", "Z0001", ok=False)
        self.fill()
        self.run_cmd("seal", "Z0001")
        self.assertEqual(self.run_cmd("status", "--detail")["previous"]["decision"], self.fields)

    def test_changed_reference(self):
        self.prepare()
        extra = self.record | {"id": "SV-02"}
        with self.ledger.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps(extra) + "\n")
        self.assertTrue(self.run_cmd("status")["active"]["ledger_changed"])
        self.run_cmd("seal", "Z0001")
        self.ledger.write_text(json.dumps(extra) + "\n", encoding="utf-8")
        self.assertTrue(self.run_cmd("status")["previous"]["ledger_changed"])

    def test_invalid_evidence_and_promotion(self):
        self.prepare()
        (self.work / "alias.md").hardlink_to(self.work / "plan.json")
        for change in (dict(evidence=["../../../research.py"]), dict(evidence=["/missing"]),
                       dict(evidence=["PLAN.JSON"]), dict(evidence=["alias.md"]),
                       dict(desk=""), dict(records=["IP-99"]), dict(records=[], action="archive"),
                       dict(independent_review=["proof.md"]), dict(lean=["proof.md"]),
                       dict(scope="all_even", action="archive")):
            with self.subTest(change=change):
                self.fill(**change)
                self.run_cmd("seal", "Z0001", ok=False)
        (self.work / "plan.json").write_text("{}", encoding="utf-8")
        self.run_cmd("status", ok=False)


class MathematicalControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.module = runpy.run_path(str(SKILL / "scripts" / "certificate.py"))

    @staticmethod
    def sample(name):
        return json.loads((SKILL / "examples" / (name + ".json")).read_text(encoding="utf-8"))

    def test_direct_support_and_threshold(self):
        # Independent check by direct square and prime divisibility.
        n = 846
        primes = {m for m in range(2, n) if all(m % d for d in range(2, isqrt(m)+1))}
        support = {m for m in range(2, n-1) if 9*n < 20*m < 10*n and n-m in primes
                   and all(m % (p*p) and (m % p or p**5 > n) for p in primes)}
        self.assertEqual(support, {383, 385, 389, 397, 403, 407, 413, 415})
        verify = self.module["verify"]
        sample = self.sample("dual")
        self.assertEqual(verify(sample)["prime_mass_lower"], "1/2")
        for change in (dict(extra=[]), dict(radius={"C35": 1}), dict(radius={"C1": 1}),
                       dict(minorant={"C1": 1}), dict(radius={"C35": 0.5}),
                       dict(window=["385/846", "1/2"]), dict(reference=[385, 389, 389])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                verify(sample | change)

    def test_zero_model_and_added_row(self):
        verify = self.module["verify"]
        for name, d in (("short", "C35"), ("signed", "C281"), ("signed", "H281")):
            with self.subTest(name=name, row=d):
                x = self.sample(name)
                self.assertTrue(verify(x)["binary"])
                with self.assertRaisesRegex(ValueError, "mismatch"):
                    verify(x | {"extra": [d]})
        for w in ([[385, 1], [389, 2]], [[407, -1], [413, 4]], [[415, 1]]):
            with self.assertRaises(ValueError):
                verify(self.sample("short") | {"weights": w})


if __name__ == "__main__":
    unittest.main()
