"""Run with python3 -B tests/test_sierpinski_residue_search.py."""

from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "research"))

from sierpinski_residue_search import residue_cover


class VariableRPeriodTest(unittest.TestCase):
    def check_certificate(self, base, modulus, period_factor, expected):
        _, hits = residue_cover(modulus, period_factor, base)
        self.assertEqual(hits.get(0), ("variable r, I", *expected))
        w, h, f = expected
        for t in (0, 1, 2, 3, 8, 127):
            with self.subTest(t=t):
                p = base + modulus * period_factor * t
                r, remainder = divmod(p + f, 5 * w * h)
                self.assertEqual(remainder, 0)
                k, remainder = divmod(5 * w * r**2 + 1, f)
                self.assertEqual(remainder, 0)
                s = k * h - r
                self.assertGreater(s, 0)
                self.assertEqual(
                    Fraction(1, p * w * r * s)
                    + Fraction(1, w * h * r)
                    + Fraction(1, w * h * s),
                    Fraction(5, p),
                )

    def test_offset_divides_twice_the_step(self):
        # r = 47 + 800*t, and 64 divides 1600.
        self.check_certificate(4401, 38000, 2, (19, 1, 64))

    def test_offset_divides_four_times_the_step(self):
        # r = 17 + 66*t, and the first multiple of 66 divisible by 264 is 4*66.
        self.check_certificate(1351, 3135, 2, (19, 1, 264))

    def test_integral_at_the_base_is_insufficient(self):
        # w=1, h=3, f=14 gives r = 23 + 7*t. The numerator is odd at t=1.
        misses, hits = residue_cover(35, 3, 331)
        self.assertIn(0, misses)
        self.assertNotIn(0, hits)

    def test_first_difference_is_required(self):
        # w=43, h=1, f=144 gives r = 35 + 36*t. The value at zero and the
        # second difference are divisible by 144. The first leaves remainder 72.
        misses, hits = residue_cover(3870, 2, 7381)
        self.assertIn(0, misses)
        self.assertNotIn(0, hits)


if __name__ == "__main__":
    unittest.main()
