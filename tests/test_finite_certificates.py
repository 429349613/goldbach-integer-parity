"""Small rejection tests for the finite arithmetic certificates.

The full, positive replays are called by verify.py. Here corruption is
introduced only in memory, never in the tracked witnesses.
"""
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import runpy
import unittest

BASE = Path(__file__).resolve().parents[1] / "certificates" / "finite"


class FiniteCertificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.deletion = runpy.run_path(str(BASE / "ip36" / "check.py"))
        cls.records = json.loads((BASE / "ip36" / "table_lp.json").read_text(encoding="utf-8"))
        cls.windows = runpy.run_path(str(BASE / "ip40" / "check.py"))
        cls.color = runpy.run_path(str(BASE / "ideas" / "colors.py"))

    def test_deletion_rejects_changed_domain_or_bound(self):
        original = next(r for r in self.records if r["N"] == 1000 and r["scale"] == 0)
        self.assertEqual(self.deletion["validate"](original)[-1], "infeasible")
        for field, wrong in (("moduli", original["moduli"][1:]), ("objective", ["0", "0"]),
                             ("x", {}), ("rounded", 0)):
            with self.subTest(field=field):
                forged = deepcopy(original)
                forged[field] = wrong
                with self.assertRaises(AssertionError):
                    self.deletion["validate"](forged)

    def test_boolean_deletions_are_distinct(self):
        record = deepcopy(next(r for r in self.records
                               if r["N"] == 1000 and r["scale"] == 15 and r["rounded"]))
        self.assertEqual(self.deletion["validate"](record)[-1], 45)
        record["integer"].append(record["integer"][0])
        with self.assertRaises(AssertionError):
            self.deletion["validate"](record)

    def test_interval_metadata_is_typed(self):
        check = self.windows["check_fields"]
        target = {"bounds": [1, 2]}
        check(deepcopy(target), target, "interval")
        for wrong in ({"bounds": [True, 2]}, {"bounds": [1.0, 2]},
                      {"bounds": [1, 3]}, {"bounds": [1]}, {"bounds": [1, 2], "more": 0}):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                check(wrong, target, "interval")

    def test_witness_loaders_disallow_duplicate_keys(self):
        for hook, exc in [(self.deletion["unique_fields"], AssertionError),
                          (self.windows["unique_keys"], ValueError)]:
            with self.subTest(hook=hook.__name__), self.assertRaises(exc):
                json.loads('{"weight":1,"weight":0}', object_pairs_hook=hook)

    def test_color_dual_sees_every_available_column(self):
        row = self.color["Row"]("mass", {5: 1, 9: 1}, "=", F(1))
        check = self.color["certify"]
        points, cost = {5, 9}, {5: 1}
        zero = {"x": {"9": "1"}, "y": {}}
        self.assertEqual(check("minimal", zero, points, [row], cost), 0)
        # The objectives agree at one and the primal is feasible. The
        # proposed dual still violates the unused column at 9.
        fake = {"x": {"5": "1"}, "y": {"mass": "1"}}
        with self.assertRaises(ArithmeticError):
            check("omitted column", fake, points, [row], cost)
        with self.assertRaises(ArithmeticError):
            check("outside support", {"x": {"25": "1"}, "y": {}}, points, [row], cost)


if __name__ == "__main__":
    unittest.main()
