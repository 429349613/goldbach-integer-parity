import copy
import json
import unittest

from boolean_diagnostic import diagnose, verify


W = ("w",)
SHIFT = ("shift", -2)
PERM = ("perm", 1)


class BooleanDiagnostics(unittest.TestCase):
    def check(self, expr, expected):
        cert = diagnose(expr)
        self.assertEqual(cert["status"], expected)
        self.assertTrue(verify(expr, json.loads(json.dumps(cert))))
        return cert

    def test_periodic_mask(self):
        expr = ("sub", ("const", 0), ("mul", W, ("mod", 7, 3)))
        cert = self.check(expr, "periodic_single_site")
        self.assertEqual(cert["period"], 7)
        self.assertEqual(cert["terms"], [
            {"factors": [["w"]], "cycle": [0, 0, 0, -1, 0, 0, 0]}
        ])
        bad = copy.deepcopy(cert)
        bad["terms"][0]["cycle"][3] = 1
        self.assertFalse(verify(expr, bad))

    def test_repeated_weights_and_constant_offset(self):
        expr = ("add", ("mul", W, ("mul", W, W)), ("const", -2))
        cert = self.check(expr, "periodic_single_site")
        self.assertEqual(cert["terms"], [
            {"factors": [], "cycle": [-2]}, {"factors": [["w"]], "cycle": [1]},
        ])

    def test_incompatible_and_exhaustive_masks(self):
        mixed = ("mul", W, SHIFT)
        expr = ("mul", mixed, ("mul", ("mod", 3, 0), ("mod", 3, 1)))
        self.assertEqual(self.check(expr, "constant")["terms"], [])
        partition = ("add", ("mod", 3, 0), ("add", ("mod", 3, 1), ("mod", 3, 2)))
        self.assertEqual(self.check(("mul", W, partition), "periodic_single_site")["period"], 1)

    def test_mapped_linear_and_unresolved_mixed(self):
        expr = ("add", ("mul", SHIFT, SHIFT), ("mul", PERM, ("mod", 5, 1)))
        self.assertEqual(self.check(expr, "mapped_linear")["boolean_degree"], 1)
        expr = ("mul", ("mul", W, PERM), ("mod", 3, 0))
        cert = self.check(expr, "unknown")
        self.assertEqual(cert["boolean_degree"], 2)
        wrong = dict(cert, status="periodic_single_site", boolean_degree=1)
        self.assertFalse(verify(expr, wrong))

    def test_distinct_periods(self):
        expr = ("add", ("mul", W, ("mod", 3, 0)), ("mul", W, ("mod", 5, 2)))
        cert = self.check(expr, "periodic_single_site")
        self.assertEqual(cert["period"], 15)
        self.assertEqual(cert["terms"][0]["cycle"][12], 2)

    def test_invalid_input_and_forged_certificate(self):
        with self.assertRaises(ValueError):
            diagnose(("reflect",))
        mixed = ("mul", W, SHIFT)
        forged = {"status": "constant", "boolean_degree": 0, "period": 1, "terms": []}
        self.assertFalse(verify(mixed, forged))
        self.assertFalse(verify(W, {}))


if __name__ == "__main__":
    unittest.main()
