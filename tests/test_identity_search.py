"""Regression and falsification tests for the offline identity search."""

from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "tools/identity_search.py"
spec = importlib.util.spec_from_file_location("identity_search", SCRIPT)
searcher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(searcher)


class IdentitySearch(unittest.TestCase):
    def test_sparsity_and_sv54(self):
        for d, expected in [(3, "2*1_P = 1 - lambda"),
                            (4, "3*1_P = 2 - lambda - V1"),
                            (5, "3*1_P = 2 - lambda - V1 + lambda*V2")]:
            result = searcher.search(d)
            solution = result["identity"]
            self.assertEqual(searcher.formula(solution), expected)
            self.assertEqual(len(solution), d - 1)
            for row in result["equations"].values():
                total = sum(solution.get(name, 0) * a for name, a in zip(result["columns"], row))
                self.assertEqual(total, row[-1])
        # Six columns. Every support of size 1, 2 or 3 was tried before this answer.
        self.assertEqual(result["supports_tested"], 44)
        self.assertEqual(searcher.search(3, unsigned=True)["identity"], {"1": 1, "V1": -1})

    def test_obstructions_cancel_every_column_but_target(self):
        for unsigned in (False, True):
            for d in range(4 if unsigned else 6, 9):
                result = searcher.search(d, unsigned)
                self.assertIsNone(result["identity"])
                witness = result["obstruction"]
                rows = result["equations"]
                n = len(result["columns"])
                sums = [sum(rows[key][i] * w for key, w in witness.items()) for i in range(n + 1)]
                self.assertEqual(sums, [0] * n + [1])

    def test_repeated_factors_and_half_weight(self):
        for m, v1, v2 in [(13**2, 1, 0), (13**3, 3, 0), (13**4, 4, 3),
                          (11**2 * 139, 2, 1), ((11 * 13)**2, 4, 3)]:
            values = searcher.features(searcher.factors(m), 5)
            self.assertEqual((values["V1"], values["V2"]), (v1, v2))

    def test_same_window_obstruction_and_change_of_measure(self):
        # In this window 4 prime atoms + 5 balanced triples + one fifth
        # power have exactly the six readings of ten unbalanced triples.
        N = 42926
        points = [14323, 14329, 16807, 14707]
        weights = [4, 5, 1, -10]
        primes = [searcher.factors(m) for m in points]
        for m, ps in zip(points, primes):
            self.assertTrue(N < 3*m < 2*N and ps[0]**6 > N)
            self.assertEqual(len(searcher.factors(N-m)), 1)
        self.assertEqual(sum(w for w, ps in zip(weights, primes) if len(ps) == 1), 4)
        for key in searcher.system(6)[0]:
            self.assertEqual(sum(w*searcher.features(ps, 6)[key]
                                 for w, ps in zip(weights, primes)), 0)
        self.assertIsNone(searcher.search(6)["identity"])
        sol = searcher.search(6, measure="log")["identity"]
        self.assertEqual(searcher.formula(sol),
                         "2*1_P = 1 - lambda - W1 + lambda*W1 + W2 - lambda*W2")
        self.assertEqual(searcher.check_points(N, 6, sol)["checked"], 531)
        del sol["lambda*W2"]
        with self.assertRaises(ArithmeticError):
            searcher.check_points(N, 6, sol)

    def test_log_columns_conserve_mass(self):
        for d in range(3, 9):
            result = searcher.search(d, measure="log")
            for row in result["equations"].values():
                self.assertEqual(sum(result["identity"].get(key, 0)*v
                                     for key, v in zip(result["columns"], row)), row[-1])
            self.assertGreater(searcher.check_points(846, d, result["identity"])["checked"], 0)

    def test_missing_term_rejected_at_integer_point(self):
        bad = searcher.search(5)["identity"]
        del bad["lambda*V2"]
        with self.assertRaisesRegex(ArithmeticError, "N=42926, m=16819"):
            searcher.check_points(42926, 5, bad)

    def test_cli_real_support(self):
        output = subprocess.check_output([sys.executable, "-I", "-B", str(SCRIPT), "--root", "5",
                                          "--json", "--holdout", "42926", "99998"], text=True)
        result = json.loads(output)
        self.assertEqual(Fraction(result["identity"]["lambda*V2"]), Fraction(1, 3))
        self.assertEqual(result["holdouts"], [
            dict(N=42926, checked=446, repeated=8, squares=0),
            dict(N=99998, checked=959, repeated=34, squares=4)])

    def test_open_window_and_input_bounds(self):
        # At N=6 the only interior point is m=3. Keep the midpoint.
        self.assertEqual(searcher.check_points(6, 5, searcher.search(5)["identity"])["checked"], 1)
        # N=4 has m=2, where equality minFac(m)^d=N does not occur for d>=3.
        self.assertEqual(searcher.check_points(4, 3, searcher.search(3)["identity"])["checked"], 1)
        for d in [2, 9]:
            with self.assertRaises(ValueError):
                searcher.search(d)
        for n in [2, 13]:
            with self.assertRaises(ValueError):
                searcher.check_points(n, 5, {})


if __name__ == "__main__":
    unittest.main()
