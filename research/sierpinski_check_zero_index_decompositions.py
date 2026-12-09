"""Check a three-unit-fraction decomposition for every prime p = 1 + STEP*j
through ten million indices, or one billion with --billion, using exact arithmetic.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import re

from sierpinski_check_adaptive42 import require
from sierpinski_zero_index_screen import STEP, check_zero_class, sieve_rows


LAST = 10_000_000
BOUND = 300_000

# j, H, U. These are witnesses, so no search or factorization is needed.
WITNESSES = (
    (212853, 3, 3749), (276776, 5, 2549), (777707, 3, 89),
    (976969, 3, 117269), (1015527, 5, 574), (1620818, 51, 132854),
    (1647272, 3, 177494), (1710248, 5, 4449), (2682615, 3, 3749),
    (2701823, 3, 16334), (2815849, 6, 81329), (3911963, 5, 974),
    (4000566, 3, 134), (4228042, 31, 149), (4387250, 3, 269),
    (4727629, 5, 39174), (4891452, 14, 28349), (5407143, 14, 11409),
    (5712118, 5, 574), (6431291, 13, 1429), (6567988, 7, 97509),
    (7329658, 3, 389), (7404412, 7, 2694), (7538330, 5, 38349),
    (7675172, 5, 5649), (8334385, 19, 15294), (8335397, 19, 94),
    (8410349, 3, 130694), (8485795, 7, 8014), (8493163, 9, 15254),
    (8514173, 5, 20649), (9084033, 5, 549),
)


def justified_exclusion(j, d):
    """Test the original quotients, independently of the computed sieve roots."""
    p = 1 + STEP * j
    if p % d == 0:
        return True
    for k, den, mod in ((4, 5, 4), (9, 10, 9), (14, 15, 7)):
        if d % mod != 1 and ((p + k) % (den*d) == 0 or (k*p + 1) % (den*d) == 0):
            return True
    if d % 5 != 1:
        for k, den in ((5, 6), (20, 21)):
            if any(n % (den*d) == 0 for n in (p+k, k*p+1, p*p+k)):
                return True
    allowed = {1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25}
    return d % 29 not in allowed and (29*p + 1) % (30*d) == 0


def check_witness(j, h, u):
    p = 1 + STEP * j
    v, rem = divmod(p*p + 5*h*h, u)
    r, rem_r = divmod(p+u, 5*h)
    s, rem_s = divmod(p+v, 5*h)
    require(rem == rem_r == rem_s == 0, f"Nonintegral witness for {j}")
    x, y, z = p*r*s, h*r, h*s
    require(min(x, y, z) > 0, f"Nonpositive denominator for {j}")
    require(Fraction(5, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z),
            f"Wrong fraction for {j}")


def justified_rows(bound):
    for d, residues in sieve_rows(bound):
        require(1 < d <= bound < 1 + STEP, "Improper divisor bound")
        for j in residues:
            require(0 <= j < d and justified_exclusion(j, d), f"Unjustified row {j} mod {d}")
        yield d, residues


def uncovered(last, bound, segment_size):
    rows = list(justified_rows(bound))
    for low in range(1, last + 1, segment_size):
        size = min(segment_size, last + 1 - low)
        left = bytearray([1]) * size
        for d, residues in rows:
            for j in residues:
                first = (j - low) % d
                left[first::d] = bytes(len(range(first, size, d)))
        i = left.find(b"\1")
        while i >= 0:
            yield low + i
            i = left.find(b"\1", i + 1)


def find_witness(j):
    p = 1 + STEP * j
    for h in range(1, 550):
        if h % 4 == 0 or gcd(p, 5*h) != 1:
            continue
        target = p*p + 5*h*h
        for u in range((-p) % (5*h), 450_000, 5*h):
            if target % u == 0:
                check_witness(j, h, u)
                return h, u
    raise ValueError(f"No direct decomposition found for j={j}")


def check_prime_periods(indices):
    classes = defaultdict(set)
    for j in indices:
        h, u = find_witness(j)
        # Moving j by this period moves p by a multiple of 5*h*u.
        period = 5*h*u // gcd(5*h*u, STEP)
        if period <= 1 or any(period % d == 0 for d in range(2, isqrt(period) + 1)):
            continue
        base = j % period
        check_witness(base, h, u)
        p0 = 1 + STEP * base
        require(gcd(p0, STEP * period) == 1, "The class forces a divisor of p")
        require(period % 4 != 3 or (p0 + 4) % period != 0,
                "The class forces a forbidden divisor of the H2 head")
        classes[period].add(base)
    # CRT counts the complement exactly over the product of the distinct primes.
    coverage = 1 - prod(Fraction(q - len(rs), q) for q, rs in classes.items())
    count = sum(len(rs) for rs in classes.values())
    # Match the complete set of residue/period pairs to the checked Lean declarations.
    lean = Path(__file__).with_name("SierpinskiZeroIndexPeriodCertificates.lean").read_text(encoding="utf-8")
    table = lean.split("def rows : List Row := [", 1)[1].split("private def base", 1)[0]
    formal_rows = re.findall(r"⟨(\d+), (\d+), \d+, \d+⟩", table)
    formal_classes = {(int(r), int(q)) for r, q in formal_rows}
    require(len(formal_rows) == count and formal_classes == {(r, q) for q, rs in classes.items() for r in rs},
            "The density calculation differs from the Lean table")
    require(len(classes) == 222 and count == 324, "Incorrect prime-period count")
    require(Fraction(628, 1000) < coverage < Fraction(629, 1000), "Wrong CRT coverage")
    print(f"{count} verified residue classes modulo {len(classes)} distinct primes "
          "cover more than 62.8% of all indices.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--billion", action="store_true", help="Check the first billion indices")
    args = parser.parse_args()
    check_zero_class()
    require(STEP == 278460 * 1863037453200, "Incorrect progression")
    # Dividing the forms by their fixed denominators preserves periodicity modulo d.
    require(STEP % lcm(5, 10, 15, 6, 21, 30) == 0, "Wrong quotient period")
    if args.billion:
        last = 1_000_000_000
        actual = list(uncovered(last, 3_000_000, 10_000_000))
        digest = sha256("".join(f"{j}\n" for j in actual).encode("ascii")).hexdigest()
        require(len(actual) == 497 and
                digest == "b23d7914bd1960bad4855dbe10185376b20776253d10cb1fc66c0246d0d3350d",
                "Indices differ from the independent cc1 screen")
        check_prime_periods(actual)
    else:
        last = LAST
        actual = list(uncovered(last, BOUND, last))
        require(actual == [j for j, _, _ in WITNESSES], "Wrong uncovered indices")
        for row in WITNESSES:
            check_witness(*row)
    print(f"Verified all {last:,} indices: {len(actual)} direct witnesses, "
          f"{last-len(actual):,} indices covered by justified divisor rows.")


if __name__ == "__main__":
    main()
