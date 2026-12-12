from fractions import Fraction as Q
import unittest

from rough_weight_search import (
    DEGREES, budgets, cell_term, max_product_upper, mesh_triples, search, triangle_check,
)
from six_pollution_family import section


class MomentSearchChecks(unittest.TestCase):
    def test_known_three_moment_inputs(self):
        s,j = budgets()
        self.assertEqual(s[:3], [1, Q(33,25), Q(173,125)])
        self.assertEqual(j[:3], [x * Q(6**6,720) for x in section(Q(1,20),Q(1,3))])
        self.assertTrue(all(row[0] == 0 for row in mesh_triples()))

    def test_cell_marginal(self):
        # For r=1, no unit upper cutoff is active. E[y1]=1/6, volume=1/120.
        self.assertEqual(cell_term(60,1,1,3,1), (1-2*(3+Q(1,6))/60)/120)
        # For r=5 use the complementary unit-simplex coordinates.
        self.assertEqual(cell_term(60,5,1,3,1), (1-2*(3+Q(5,6))/60)/120)
        self.assertEqual(max_product_upper((8,9,9,10,10,10),60), 9*10*10*Q(31,3)**3)

    def test_triangle_upper_on_constant_and_linear_kernels(self):
        self.assertIsNone(triangle_check((0,0,0,0),depth=0))
        self.assertIsNone(triangle_check((1,0,0,0),depth=0))
        # The exact K3=24abc is >= 24*(1/5)^2*(3/5) everywhere.
        self.assertLessEqual(triangle_check((0,-13,0,0)), -7)

    def test_height_ten_and_strict_margins(self):
        self.assertEqual(len(DEGREES),4)
        result = search(10,60)
        audits = result["audits"]
        self.assertEqual(result["coefficient_vectors"],21**4)
        self.assertEqual([x["weights"] for x in audits], [(10,1,1,-9),(10,1,2,-10)])
        self.assertEqual(result["after_cell_test"],0)
        for record, threshold in zip(audits, [Q(87,10000),Q(106,10000)]):
            self.assertLess(record["single_box_lower"],record["model_budget"])
            self.assertGreater(record["excess_lower"],threshold)
            self.assertLessEqual(record["rough_triple_upper"],-7)


if __name__ == "__main__":
    unittest.main()
