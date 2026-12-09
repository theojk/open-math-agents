#!/usr/bin/env python3
"""Certify residue cuts for the even Sierpiński branch p = 6 mod 23."""

from collections import Counter
from math import gcd, lcm

from sierpinski_check_cofactor_support import COFACTOR_PERIOD, FULL_PERIOD, REMAINING, lean_list
from sierpinski_check_global345 import hits, interpolate_row, verify as verify345
from sierpinski_check_global4830 import (
    GAP19, certificates_from_lean, even_core_classes, new_rows, residue_pairs,
)


PROJECTION = 899_149_350
CLASSES = (128_507_412, 149_417_862, 407_553_762, 428_464_212)
COORDINATOR = (
    (3509, 3047, ("I", 242, 174, 5939)),
    (65, 62, ("I", 845, 1, 1169)),
)
REMAINING_ROWS = tuple((75 * d, 12 + 75 * r) for d, r in REMAINING)


def old_core_classes():
    original = verify345()["surviving_mod345"]
    seven = certificates_from_lean("SierpinskiOddSeven", 5)
    base = {t for t in range(4830) if t % 345 in original and not hits(t, seven)}
    assert len(base) == 82
    prior = certificates_from_lean("SierpinskiOddIndexCover", 10)
    prior.extend(interpolate_row(*row) for row in GAP19)
    branch = lean_list("SierpinskiOddThree", "residues")
    return [(m, t) for m, t, survives in
            even_core_classes(base, branch, residue_pairs(prior), residue_pairs(new_rows()))
            if survives]


def intersection_weight(t, rows):
    """Count compatible lifts of t from COFACTOR_PERIOD to FULL_PERIOD."""
    residue, period = t, COFACTOR_PERIOD
    for d, a in rows:
        shared = gcd(period, d)
        if (a - residue) % shared:
            return 0
        step = d // shared
        residue += period * ((a - residue) // shared * pow(period // shared, -1, step) % step)
        period *= step
    assert FULL_PERIOD % period == 0
    return FULL_PERIOD // period


def old_weight(t, *required):
    # The five Remaining rows are disjoint because their m residues modulo 5 differ.
    return intersection_weight(t, required) - sum(
        intersection_weight(t, (*required, row)) for row in REMAINING_ROWS
    )


def verify_coordinator(core):
    first, second = residue_pairs([interpolate_row(*row) for row in COORDINATOR])
    assert lcm(PROJECTION, first[0]) == 11 * PROJECTION
    assert COFACTOR_PERIOD % PROJECTION == FULL_PERIOD % first[0] == 0
    assert all(d % (75 * 5) == 0 for d, _ in REMAINING_ROWS)
    assert len({(r - 12) // 75 % 5 for _, r in REMAINING_ROWS}) == len(REMAINING_ROWS)
    assert [a for a in range(12, lcm(75, second[0]), 75) if a % 13 == 10] == [387]
    assert 387 % second[0] == second[1]

    old, after = Counter(), Counter()
    for _, t in core:
        a = t % PROJECTION
        old[a] += old_weight(t)
        after[a] += old_weight(t) - old_weight(t, first)
    assert tuple(sorted(old)) == CLASSES
    assert sum(old.values()) == 4_922_280 and sum(after.values()) == 4_704_480
    return old, after


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    old, after = verify_coordinator(old_core_classes())
    print("Period", FULL_PERIOD)
    for a in CLASSES:
        print(a, old[a], after[a], old[a] - after[a])
    print("Total", sum(old.values()), sum(after.values()))
    print("The second row excludes t = 10 mod 13 on t = 12 mod 75.")


if __name__ == "__main__":
    main()
