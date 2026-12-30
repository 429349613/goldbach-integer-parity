"""Protocol 2 black-box entrypoint tests (all fixtures synthetic and isolated)."""
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CERT = Path(".agents/skills/integer-goldbach-parity")
SOURCES = ("desk", "arxiv", "hexagon", "zenodo", "forum", "github")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class ProtocolEntrypoint(unittest.TestCase):
    def setUp(self):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.root = Path(td.name) / "isolated"
        self.root.mkdir()
        for name in ("theory.py", "theory_protocol.py", "research.py"):
            shutil.copyfile(ROOT / name, self.root / name)
        self.ledger = self.root / "ledger/records.jsonl"
        self.ledger.parent.mkdir()
        record = dict(id="SV-01", status="fixture", idea="synthetic test", reason="test only",
                      evidence="nothing mathematical is claimed", refs=[])
        self.ledger.write_text(json.dumps(record) + "\n", encoding="utf-8")
        for folder in ("scripts", "examples"):
            shutil.copytree(ROOT / CERT / folder, self.root / CERT / folder)
        self.home = self.root / ".local/theory"

    def run_cli(self, *args, ok=True):
        out = subprocess.run([sys.executable, "-I", "-B", str(self.root / "theory.py"), *args],
                             cwd=self.root.parent, capture_output=True, encoding="utf-8", timeout=10)
        self.assertEqual(out.returncode == 0, ok, out.stderr + out.stdout)
        return json.loads(out.stdout) if ok else out.stderr

    def begin(self, label, *, gap="synthetic-gap", more=(), ok=True, p5="direct", test=None):
        args = ("begin", "--track", "structure", "--claim", f"claim {label}", "--step", f"step {label}",
                "--test", test or f"test {label}", "--stop", f"stop {label}",
                "--protocol", "2", "--gap", gap, "--lever", f"lever {label}", "--before",
                "prior quantity of this fixture" if gap == "synthetic-gap" else f"before {gap}",
                "--win", f"desired gain {label}", "--forbidden-ops", "cutoff tuning", "--p5", p5)
        return self.run_cli(*args, *more, ok=ok)

    def dump(self, path, data):
        path.write_text(json.dumps(data, ensure_ascii=False) + "\n", encoding="utf-8")

    def historical_plan(self, i, *, gap=None, schema=None):
        # Write a pre-existing draft in the original format, without a CLI downgrade switch.
        key = f"Z{i:04d}"
        folder = self.home / key
        folder.mkdir(parents=True)
        previous = digest(self.home / f"Z{i-1:04d}" / "seal.json") if i > 1 else None
        plan = dict(id=key, previous=previous, ledger=digest(self.ledger), track="structure",
                    claim=f"claim {key}", step=f"step {key}", test=f"test {key}", stop=f"stop {key}")
        if gap:
            (folder / "team").mkdir()
            plan.update(protocol=2, team="six", goal="eventual", gap=gap, phase="probe",
                        gap_parent=None, unlock=None, uses=[], lever=f"lever {key}",
                        before=f"before {gap}", win=f"desired gain {key}")
            if schema is not None:
                plan["decision_schema"] = schema
        self.dump(folder / "plan.json", plan)
        (folder / "plan.sha256").write_text(digest(folder / "plan.json"), encoding="ascii")
        self.dump(folder / "decision.json", {})

    def populate(self, key, label, *, action="incubate", scope="identity", reach="piece",
                 budget=None, verdict="pass", effect="part", gap="synthetic-gap",
                 same_author=False, malicious_digest=False, preflight="pass", duplicate=None,
                 kind="bound", new=True, p5=None):
        d = self.home / key
        schema = json.loads((d / "plan.json").read_text(encoding="utf-8")).get("decision_schema")
        team = d / "team"
        for x in ("target", "attack", "invent", "replay"):
            (team / f"{x}.md").write_text(f"SYNTHETIC ONLY: {label} {x} independently named fixture.\n",
                                       encoding="utf-8")
        if duplicate is not None:
            (team / "attack.md").write_bytes((self.home / duplicate / "team/attack.md").read_bytes())
        pre = team / "preflight.json"
        self.dump(pre, {k: dict(verdict=preflight, note=f"fixture {k} {label}")
                        for k in ("main_term", "coefficients", "margin")})
        inv = digest(pre) if not malicious_digest else "0"*64
        proof = dict(plan_sha256=digest(d / "plan.json"), preflight_sha256=inv)
        self.dump(team / "challenge.json", proof | dict(author="fixture-referee", verdict=verdict,
                  attempt="separate synthetic calculation", boundary="test fixture not a proof",
                  delta=f"part under test {label}"))
        self.dump(team / "value.json", proof | dict(author="fixture-referee" if same_author else "fixture-value",
                  vote="fund", gap=gap, effect=effect, why="label test only",
                  deletion="test outcome removed", kill="stop on counterexample"))
        fields = dict.fromkeys(SOURCES[:3] if schema is None else SOURCES, "offline fixture")
        if schema == 3:
            fields["p5"] = (p5 if p5 is not None else
                            dict(status="direct", basis="fixed support test", old=None, new=None))
        self.dump(d / "decision.json", dict(action=action, scope=scope, records=["SV-01"],
                  finding=f"fixture finding {label}", keep=f"fixture material {label}",
                  first_gap=f"fixture gap {label}", next_test=f"fixture next check {label}",
                  **fields,
                  evidence=["team/target.md", "team/attack.md", "team/invent.md"],
                  checks=["team/replay.md"], independent_review=["team/challenge.json"], lean=[],
                  impact=dict(kind=kind, reach=reach, new=new, after=f"changed bound {label}",
                              remaining="fixture balances", without="changes sign budget",
                              consumer="synthetic downstream row", budget=budget)))

    def work_snapshot(self):
        return {p.relative_to(self.root).as_posix(): digest(p) for p in self.root.rglob("*") if p.is_file()}

    def test_legacy_commands_preserve_older_plan(self):
        before = self.ledger.read_bytes()
        self.historical_plan(1)
        snapshot = self.work_snapshot()
        check = self.run_cli("check")
        self.assertEqual(len(check["certificates"]), 3)
        self.assertNotIn("protocol", check["active"]["plan"])
        self.assertEqual(self.run_cli("assess")["route"], "legacy_unrated")
        self.assertEqual(self.run_cli("roles")["files"], {})
        self.assertEqual(self.run_cli("recall", "Z0001")[0]["id"], "Z0001")
        self.assertEqual(self.run_cli("audit")["legacy_unrated"], 0)
        self.assertEqual(self.run_cli("backtest", "--rows")["protocol2_receipts_replayed"], 0)
        self.assertEqual(self.work_snapshot(), snapshot)
        self.assertEqual(self.ledger.read_bytes(), before)

    def test_previous_v2_receipts_keep_original_fields_and_routing(self):
        # Reconstruct old-format inputs only in this temporary test workspace.
        for i, (scope, reach, kind, effect, route) in enumerate((
                ("construction", "aux", "operation", "tool", "transfer"),
                ("estimate", "piece", "bound", "part", "test"),
                ("identity", "piece", "bound", "whole", "store")), 1):
            key, gap = f"Z{i:04d}", f"legacy-{i}"
            self.historical_plan(i, gap=gap)
            self.populate(key, key, gap=gap, action="pause", scope=scope, reach=reach,
                          kind=kind, effect=effect)
            self.assertEqual(self.run_cli("seal", key)["gate"]["route"], route)
        snapshot = self.work_snapshot()
        self.assertEqual(self.run_cli("status")["sealed"], 3)
        self.assertEqual(self.run_cli("backtest")["protocol2_receipts_replayed"], 3)
        self.assertEqual(self.work_snapshot(), snapshot)

    def test_schema2_receipt_replays_and_only_funds_its_declared_test(self):
        self.historical_plan(1, gap="synthetic-gap", schema=2)
        self.populate("Z0001", "schema2")
        gate = self.run_cli("seal", "Z0001")["gate"]
        self.assertTrue(gate["ticket"])
        self.assertNotIn("p5", gate)
        snapshot = self.work_snapshot()
        self.assertEqual(self.run_cli("backtest")["protocol2_receipts_replayed"], 1)
        self.begin("renamed", more=("--uses", "Z0001"), ok=False)
        self.assertEqual(self.work_snapshot(), snapshot)
        self.begin("transfer", more=("--uses", "Z0001"), test="fixture next check schema2")
        current = self.run_cli("status")["active"]["plan"]
        self.assertEqual((current["decision_schema"], current["phase"]), (3, "consume"))
        self.assertEqual(self.run_cli("recall", "Z0001")[0]["gate"], gate)

    def test_begin_cannot_skip_antitemplate_and_p5(self):
        old = ("begin", "--track", "structure", "--claim", "new claim", "--step", "step one",
               "--test", "refute", "--stop", "empty support")
        base = old + ("--gap", "stable-gap", "--lever", "independent input",
                      "--before", "old value", "--win", "net gain")
        ops = ("--forbidden-ops", "cutoff tuning")
        mode = ("--p5", "ratio")
        snapshot = self.work_snapshot()
        for args in (old, old + ("--protocol", "1"), base, base + mode, base + ops,
                     base + mode + ("--forbidden-ops", " "), base + ops + ("--p5", "unknown"),
                     base + ops + mode + ("--protocol", "1")):
            with self.subTest(args=args):
                self.run_cli(*args, ok=False)
                self.assertEqual(self.work_snapshot(), snapshot)

    def test_p5_margin_collapse_and_equal_ratios_block_a_ticket(self):
        self.begin("shrink", p5="ratio")
        old = dict(error="1/2", margin=1)
        for new in (dict(error="1/4", margin="1/4"), dict(error="1/8", margin="1/4")):
            with self.subTest(new=new):
                p5 = dict(status="bounded", basis="same normalization", old=old, new=new)
                self.populate("Z0001", "shrink", p5=p5)
                gate = self.run_cli("assess")
                self.assertEqual(gate["route"], "park")
                self.assertCountEqual(gate["allowed"], ["pause", "switch"])
                self.assertFalse(gate["eligible_on_seal"] or gate["ticket"])
                self.run_cli("seal", "Z0001", ok=False)
        self.populate("Z0001", "shrink", p5=p5, action="switch")
        self.assertFalse(self.run_cli("seal", "Z0001")["gate"]["ticket"])
        self.begin("second", more=("--uses", "Z0001"), test="fixture next check shrink", ok=False)

    def test_p5_compares_exact_ratios_and_rejects_bad_inputs(self):
        self.begin("exact", p5="ratio")
        # These two ratios coincide in binary64 but differ over the rationals.
        big = 10**30
        old = dict(error=big, margin=big)
        new = dict(error=big - 1, margin=big)
        good = dict(status="bounded", basis="same finite unit", old=old, new=new)
        for bad in (dict(error=-1), dict(margin=0), dict(margin="-1/2"),
                    dict(error=0.5), dict(margin=True), dict(error="1/0"), dict(extra=1)):
            with self.subTest(bad=bad):
                self.populate("Z0001", "exact", p5=good | dict(new=new | bad))
                self.run_cli("assess", ok=False)
        for bad in (dict(basis=" "), dict(old=None), dict(status="direct", old=None, new=None),
                    dict(status="model"), dict(status="skip", old=None, new=None)):
            with self.subTest(bad=bad):
                self.populate("Z0001", "exact", p5=good | bad)
                self.run_cli("assess", ok=False)
        self.populate("Z0001", "exact", p5=good)
        decision = self.home / "Z0001/decision.json"
        draft = json.loads(decision.read_text(encoding="utf-8"))
        self.dump(decision, {k: v for k, v in draft.items() if k != "p5"})
        self.run_cli("seal", "Z0001", ok=False)
        self.dump(decision, draft)
        self.assertTrue(self.run_cli("assess")["eligible_on_seal"])
        gate = self.run_cli("seal", "Z0001")["gate"]
        self.assertTrue(gate["ticket"])
        self.assertEqual((gate["p5"]["old"], gate["p5"]["new"]), ("1", f"{big-1}/{big}"))
        self.assertEqual(self.run_cli("backtest")["protocol2_receipts_replayed"], 1)

    def test_p5_unknown_or_model_only_never_funds_a_second_round(self):
        for i, mode in enumerate(("direct", "ratio"), 1):
            key, gap = f"Z{i:04d}", f"{mode}-gap"
            self.begin(mode, gap=gap, p5=mode)
            if mode == "direct":
                p5 = dict(status="bounded", basis="changed mode", old=dict(error=1, margin=1),
                          new=dict(error=0, margin=1))
                self.populate(key, mode, gap=gap, p5=p5)
                self.run_cli("assess", ok=False)
            for status in ("failed", "model", "unknown"):
                with self.subTest(mode=mode, status=status):
                    p5 = dict(status=status, basis="no certified comparison", old=None, new=None)
                    self.populate(key, mode, gap=gap, p5=p5)
                    gate = self.run_cli("assess")
                    self.assertEqual(gate["route"], "park")
                    self.assertCountEqual(gate["allowed"], ["pause", "switch"])
                    self.assertFalse(gate["eligible_on_seal"])
            self.populate(key, mode, gap=gap, p5=p5, action="pause")
            self.assertFalse(self.run_cli("seal", key)["gate"]["ticket"])

    def test_current_v2_decision_example_and_six_sources(self):
        self.begin("example")
        folder = self.home / "Z0001"
        decision = folder / "decision.json"
        plan = json.loads((folder / "plan.json").read_text(encoding="utf-8"))
        self.assertEqual(plan["decision_schema"], 3)
        self.assertEqual(plan["forbidden_ops"], "cutoff tuning")
        self.assertEqual(plan["p5"], "direct")
        empty = json.loads(decision.read_text(encoding="utf-8"))
        self.assertTrue(all(empty[k] == "" for k in SOURCES))
        self.populate("Z0001", "example")
        template = self.root / CERT / "examples/v2/decision.json"
        sample = json.loads(template.read_text(encoding="utf-8"))
        self.assertEqual(set(sample), set(empty))
        for source in SOURCES:
            with self.subTest(source=source):
                self.dump(decision, sample | {source: " "})
                self.assertIn(source, self.run_cli("assess", ok=False))
        self.dump(decision, {k: v for k, v in sample.items() if k not in SOURCES[3:]})
        self.assertIn("zenodo", self.run_cli("seal", "Z0001", ok=False))
        shutil.copyfile(template, decision)
        gate = self.run_cli("assess")
        self.assertEqual(gate["budget"]["net"], "5/8")
        self.assertFalse(gate["budget"]["strictly_improved"])
        self.assertEqual(gate["route"], "test")
        self.assertFalse(self.run_cli("seal", "Z0001")["gate"]["ticket"])
        self.assertEqual(self.run_cli("recall", "Z0001")[0]["decision"], sample)

    def test_quantifiers_and_reach_are_independent_below_endpoint(self):
        self.begin("quantifiers")
        for scope in ("subsequence", "eventual", "all_even", "order"):
            for reach, effect, route in (("total", "whole", "review"), ("piece", "part", "test"),
                                         ("aux", "tool", "transfer"), ("model", "none", "store")):
                with self.subTest(scope=scope, reach=reach):
                    self.populate("Z0001", "quantifiers", scope=scope, reach=reach, effect=effect)
                    self.assertEqual(self.run_cli("assess")["route"], route)
        for scope, reach in (("estimate", "piece"), ("construction", "aux"),
                             ("subsequence", "endpoint"), ("identity", "total"),
                             ("finite", "total"), ("average", "piece"), ("conditional", "piece")):
            with self.subTest(scope=scope, reach=reach):
                self.populate("Z0001", "quantifiers", scope=scope, reach=reach)
                self.run_cli("assess", ok=False)
        self.populate("Z0001", "quantifiers", action="review", scope="eventual", reach="total",
                      effect="whole", budget=dict(old=-1, main=0, losses={}, unpaid=[]))
        gate = self.run_cli("seal", "Z0001")["gate"]
        self.assertEqual(gate["route"], "review")
        self.assertFalse(gate["budget"]["strictly_positive"])
        self.assertFalse(gate["ticket"] or gate["math_certified"])

    def test_stronger_blind_effect_requires_reassessment(self):
        self.begin("dispute")
        for reach, effect in (("aux", "part"), ("aux", "whole"), ("piece", "whole")):
            with self.subTest(reach=reach, effect=effect):
                self.populate("Z0001", "dispute", reach=reach, effect=effect)
                gate = self.run_cli("assess")
                self.assertEqual(gate["route"], "reassess")
                self.assertFalse(gate["eligible_on_seal"])
                self.assertIn(effect, gate["reason"])
                self.assertIn(reach, gate["reason"])
        self.run_cli("seal", "Z0001", ok=False)
        self.populate("Z0001", "dispute", action="review", reach="piece", effect="whole")
        gate = self.run_cli("seal", "Z0001")["gate"]
        self.assertEqual(gate["route"], "reassess")
        self.assertFalse(gate["ticket"])

    def test_assess_reports_pending_reviews_after_preflight_passes(self):
        self.begin("waiting")
        self.populate("Z0001", "waiting")
        missing = ["team/challenge.json", "team/replay.md", "team/value.json"]
        for name in missing:
            (self.home / "Z0001" / name).unlink()
        snapshot = self.work_snapshot()
        pending = self.run_cli("assess")
        self.assertEqual(pending["route"], "pending")
        self.assertEqual(pending["unmet"], [])
        self.assertEqual(pending["missing_review"], missing)
        self.assertIn("challenge.json", pending["note"])
        self.assertFalse(pending["ticket"])
        self.run_cli("seal", "Z0001", ok=False)
        self.assertEqual(self.work_snapshot(), snapshot)

    def test_missing_blind_vote_does_not_hide_negative_review(self):
        self.begin("stop")
        for verdict, route in (("pass", "pending"), ("fail", "retire")):
            with self.subTest(verdict=verdict):
                self.populate("Z0001", "stop", action="switch", verdict=verdict)
                (self.home / "Z0001/team/value.json").unlink()
                self.assertEqual(self.run_cli("assess")["route"], route)
        self.assertEqual(self.run_cli("seal", "Z0001")["gate"]["route"], "retire")

    def test_solo_can_preserve_one_file_without_fictitious_reviews(self):
        self.begin("solo", more=("--team", "solo"))
        folder = self.home / "Z0001"
        (folder / "proof.md").write_text("test-only independent calculation", encoding="utf-8")
        sample = json.loads((self.root / CERT / "examples/v2/decision.json").read_text(encoding="utf-8"))
        self.dump(folder / "decision.json", sample | dict(evidence=["proof.md"], checks=[], independent_review=[]))
        self.assertEqual(self.run_cli("assess")["route"], "reassess")
        gate = self.run_cli("seal", "Z0001")["gate"]
        self.assertFalse(gate["complete"] or gate["ticket"])
        self.assertIn("单人", gate["reason"])

    def test_probe_preview_seal_consume_no_second_ticket(self):
        before = self.ledger.read_bytes()
        self.begin("first")
        self.assertEqual(len(self.run_cli("roles")["files"]), 6)
        self.assertEqual(self.run_cli("assess")["route"], "pending")
        self.populate("Z0001", "first")
        steady = self.work_snapshot()
        draft = self.run_cli("assess")
        self.assertEqual(draft["route"], "test")
        self.assertTrue(draft["eligible_on_seal"])
        self.assertFalse(draft["ticket"])
        self.assertEqual(self.work_snapshot(), steady)
        self.assertTrue(self.run_cli("seal", "Z0001")["gate"]["ticket"])
        sealed = self.work_snapshot()
        self.begin("second", more=("--uses", "Z0001"), ok=False)
        self.assertEqual(self.work_snapshot(), sealed)
        self.begin("second", more=("--before", "second bound", "--uses", "Z0001"),
                   test="fixture next check first")
        self.assertEqual(self.run_cli("roles")["phase"], "consume")
        self.populate("Z0002", "second")
        self.assertFalse(self.run_cli("assess")["ticket"])
        self.run_cli("seal", "Z0002", ok=False)
        self.populate("Z0002", "second", action="switch")
        self.assertFalse(self.run_cli("seal", "Z0002")["gate"]["ticket"])
        rejected = self.begin("third", more=("--uses", "Z0002"), ok=False)
        self.assertIn("续投", rejected)
        renamed = self.begin("third", gap="renamed", more=("--before", "second bound。"), ok=False)
        self.assertIn("同一前界", renamed)
        self.assertEqual(self.ledger.read_bytes(), before)
        self.assertEqual(self.run_cli("backtest")["protocol2_receipts_replayed"], 2)

    def test_stable_gap_and_independent_unlock(self):
        self.begin("first")
        self.populate("Z0001", "first", action="pause", preflight="unknown")
        self.run_cli("seal", "Z0001")
        eq = self.begin("first。", gap="renamed", ok=False)
        self.assertIn("重复", eq)
        self.assertEqual(self.run_cli("gaps", "synthetic")[0]["gap"], "synthetic-gap")
        inp = self.home / "inputs" / "novel.md"
        inp.parent.mkdir()
        inp.write_text("GAP synthetic-gap\nPREVIOUS Z0001\nINPUT a synthetic new lift\n"
                       "DELTA independent coordinate split\nTEST fresh corner data\n", encoding="utf-8")
        unlock = ("--uses", "Z0001", "--unlock", "novel.md")
        self.assertIn("TEST", self.begin("second", more=unlock, ok=False))
        self.begin("second", more=unlock, test="fresh corner data")
        self.assertEqual(self.run_cli("roles")["phase"], "reopen")
        locked = self.home / "Z0002" / "unlock.md"
        self.assertEqual(digest(locked), digest(inp))
        inp.write_text("the original input can be superseded without changing the frozen copy\n", encoding="utf-8")
        self.assertEqual(self.run_cli("status")["active"]["id"], "Z0002")
        locked.write_text("tampered\n", encoding="utf-8")
        self.run_cli("status", ok=False)

    def test_unlock_requires_fresh_input_not_a_new_description_of_the_test(self):
        self.begin("first")
        self.populate("Z0001", "first", action="pause")
        self.run_cli("seal", "Z0001")
        path = self.home / "inputs" / "novel.md"
        path.parent.mkdir()
        args = ("--unlock", "novel.md", "--uses", "Z0001")
        content = ("GAP synthetic-gap\nPREVIOUS Z0001\nINPUT independent lemma\n"
                   "DELTA new estimate\nTEST test second\n")
        path.write_text(content.replace("independent lemma", "TODO"), encoding="utf-8")
        self.assertIn("INPUT", self.begin("second", more=args, ok=False))
        path.write_text(content, encoding="utf-8")
        self.begin("second", more=args)
        self.populate("Z0002", "second", action="switch")
        self.run_cli("seal", "Z0002")
        path.write_text(content.replace("Z0001", "Z0002").replace("second", "third"), encoding="utf-8")
        msg = self.begin("third", more=(*args[:-1], "Z0002"), ok=False)
        self.assertIn("INPUT", msg)

    def test_no_ticket_for_placeholder_or_duplicate_transfer(self):
        self.begin("first")
        self.populate("Z0001", "first")
        path = self.home / "Z0001" / "decision.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        for value in ("TODO", "test first。"):
            self.dump(path, data | dict(next_test=value))
            self.assertIn("next_test", self.run_cli("seal", "Z0001", ok=False))

    def test_reject_forged_votes_and_bad_preflight(self):
        self.begin("alpha")
        self.populate("Z0001", "alpha", malicious_digest=True)
        self.assertIn("指纹", self.run_cli("assess", ok=False))
        self.populate("Z0001", "alpha", same_author=True)
        self.assertIn("署名", self.run_cli("assess", ok=False))
        self.populate("Z0001", "alpha", preflight="fail")
        self.assertFalse(self.run_cli("assess")["preflight_pass"])
        self.run_cli("seal", "Z0001", ok=False)
        ref = self.home / "Z0001/team/challenge.json"
        ref.unlink()
        pending = self.run_cli("assess")
        self.assertIn("main_term", pending["unmet"])
        self.assertFalse(pending["ticket"])
        self.populate("Z0001", "alpha", verdict="fail", action="switch")
        gate = self.run_cli("seal", "Z0001")["gate"]
        self.assertEqual(gate["route"], "retire")
        self.assertFalse(gate["ticket"])

    def test_duplicate_json_fields_cannot_replace_a_negative_vote(self):
        self.begin("alpha")
        self.populate("Z0001", "alpha", verdict="fail", action="switch")
        challenge = self.home / "Z0001/team/challenge.json"
        text = challenge.read_text(encoding="utf-8").strip()
        challenge.write_text(text[:-1] + ', "verdict": "pass"}\n', encoding="utf-8")
        self.assertIn("重复 JSON 字段", self.run_cli("assess", ok=False))
        self.run_cli("seal", "Z0001", ok=False)

    def test_real_endpoint_fences(self):
        self.begin("alpha")
        base = dict(old=0, main=1, losses={"tail": "1/4"}, unpaid=[])
        for budget, scope in ((base, "finite"), (base, "average"),
                              (base | {"unpaid": ["corner"]}, "eventual"),
                              (base | {"old": -1, "main": 0, "losses": {}}, "eventual"),
                              (base | {"losses": {"tail": 0.25}}, "eventual"),
                              (base | {"losses": {"tail": True}}, "eventual"),
                              (base | {"losses": {"tail": "-1/4"}}, "eventual")):
            with self.subTest(budget=budget, scope=scope):
                self.populate("Z0001", "alpha", scope=scope, reach="endpoint", effect="whole", budget=budget)
                self.run_cli("assess", ok=False)
        self.populate("Z0001", "alpha", scope="eventual", reach="endpoint", effect="whole", budget=base)
        view = self.run_cli("assess")
        self.assertEqual(view["budget"]["gain"], "3/4")
        self.assertFalse(view["math_certified"])
        self.assertEqual(view["allowed"], ["review"])
        self.run_cli("seal", "Z0001", ok=False)
        self.populate("Z0001", "alpha", action="review", scope="eventual", reach="endpoint",
                      effect="whole", budget=base)
        done = self.run_cli("seal", "Z0001")["gate"]
        self.assertFalse(done["ticket"] or done["math_certified"])

    def test_no_new_credit_for_reused_evidence(self):
        self.begin("first")
        self.populate("Z0001", "first", action="pause", preflight="unknown")
        self.run_cli("seal", "Z0001")
        self.begin("other", gap="other-gap")
        self.populate("Z0002", "other", gap="other-gap", duplicate="Z0001")
        self.assertIn("重复", self.run_cli("assess", ok=False))
        self.assertNotIn("gate", self.run_cli("recall", "Z0002")[0])

    def test_solo_cannot_acquire_a_team_ticket(self):
        self.begin("sol", more=("--team", "solo"))
        self.assertEqual(self.run_cli("roles")["files"], {})
        self.populate("Z0001", "sol")
        self.assertFalse(self.run_cli("assess")["complete"])
        self.run_cli("seal", "Z0001", ok=False)
        self.populate("Z0001", "sol", action="pause")
        self.assertFalse(self.run_cli("seal", "Z0001")["gate"]["ticket"])

    def test_finite_obstruction_can_attach_lean_witness_at_model_reach(self):
        self.begin("finlean")
        self.populate("Z0001", "finlean", action="pause", scope="finite", reach="model",
                      kind="obstruction", effect="none")
        d = self.home / "Z0001"
        (d / "witness.lean").write_text("theorem finite_witness : True := trivial\n", encoding="utf-8")
        dec = json.loads((d / "decision.json").read_text(encoding="utf-8"))
        dec["lean"] = ["witness.lean"]
        self.dump(d / "decision.json", dec)
        view = self.run_cli("assess")
        self.assertTrue(view["complete"])
        self.assertIn("pause", view["allowed"])

        # Finite scope claiming piece reach with Lean still fails.
        dec["impact"]["reach"] = "piece"
        self.dump(d / "decision.json", dec)
        self.assertIn("形式化交付", self.run_cli("assess", ok=False))


if __name__ == "__main__":
    if sys.argv[1:] == ["--stress-json"]:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(ProtocolEntrypoint)
        log = io.StringIO()
        run = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
        if not run.wasSuccessful():
            sys.exit(log.getvalue())
        print(json.dumps(dict(passed=run.testsRun, synthetic=True, edited_research=False,
                              disputes="tested", math_certified=False)))
    else:
        unittest.main()
