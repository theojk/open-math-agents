#!/usr/bin/env python3
"""Check global Sierpiński rows and the divisor restriction on p = 6 mod 23."""

import json
import re
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import gcd, lcm, prod
from pathlib import Path

from sierpinski_check_cofactor_support import (
    COFACTOR_PERIOD, CRT_STEP, FULL_PERIOD, REMAINING, lean_list,
)
from sierpinski_check_global345 import BASE, checked_row, hits, interpolate_row, verify as verify345
from sierpinski_check_joint_support import MODULUS, U
from sierpinski_check_pair_support import load_covers


NEW = (
    (35, 30, ("variable r, I", 1, 5, 49)),
    (35, 23, ("variable r, I", 1, 5, 294)),
    (25, 8, ("I", 15, 5, 29)),
    (25, 18, ("I", 325, 1, 129)),
    (25, 23, ("I", 50, 6, 179)),
    (86, 2, ("affine II", 1, 3, 344)),
    (55, 37, ("I", 110, 1, 469)),
    (4807, 4066, ("affine II", 12, 561, 3059)),
)
GAP19 = (
    (55, 17, ("I", 1, 110, 19)),
    (25, 13, ("I", 25, 2, 329)),  # The gap-19 test uses a different identity here.
)


def new_rows():
    rows = [interpolate_row(*args) for args in NEW]
    # At t = 225 + 253*j the coefficients of w = (p+299)/110
    # and k = (20*w+1)/299 are integral. Here r=2, h=11, s=11*k-2.
    w = (569580, 640458)
    k = (38099, 42840)
    p = (1 + BASE * 225, BASE * 253)
    assert (110 * w[0], 110 * w[1]) == (p[0] + 299, p[1])
    assert (299 * k[0], 299 * k[1]) == (20 * w[0] + 1, 20 * w[1])
    rows.append(checked_row(253, 225, "variable w, I", (
        (2,), (11 * k[0] - 2, 11 * k[1]), k, (11,), w,
    )))
    return rows


def certificates_from_lean(name, expected):
    content = Path(__file__).with_name(name + ".lean").read_text(encoding="utf-8")
    pattern = r"⟨(\d+),\s*(\d+),\s*(true|false),\s*" + r",\s*".join([r"\[([\d, ]+)\]"] * 5) + r"⟩"
    rows = [checked_row(int(d), int(a), "I" if type_i == "true" else "II",
                        [tuple(map(int, p.split(","))) for p in polys])
            for d, a, type_i, *polys in re.findall(pattern, content)]
    assert len(rows) == expected
    return rows


def residue_pairs(rows):
    return [(row["period"], row["residue"]) for row in rows]


def exclusions(rows):
    grouped = {}
    for d, a in rows:
        grouped.setdefault(d, set()).add(a)
    return tuple(grouped.items())


def excluded(t, grouped):
    return any(t % d in residues for d, residues in grouped)


def global_count(base, old, new):
    # The 82-class baseline, the two explicit gap-19 overlaps and the
    # earlier odd-index tables, whose identities also hold on even inputs.
    core = lcm(4830, *(d for d, _ in new))
    period = lcm(core, *(d for d, _ in old))
    assert period == 8 * 29 * core and gcd(BASE * core, 29) == 1
    extras = [(d, a) for d, a in old if core % d]
    assert set(extras) == {(9570, 6237), (92, 87), (304, 133)}
    assert gcd(core, 9570) == 330 and (1 + BASE * 6237) % 29 != 0
    assert gcd(core, 92) == 46 and gcd(core, 304) == 38
    assert (87 - 133) % gcd(92, 304) != 0
    # Each class has 8 two-adic and 28 prime-admissible mod-29 lifts.
    # The rows of periods 92 and 304 hit disjoint sets of 4 and 1 two-adic
    # lifts, respectively, when their shared coordinates agree.
    total_lifts = 8 * 28
    old = exclusions([row for row in old if row not in extras])
    new = exclusions(new)
    counts = Counter()
    for a in base:
        for t in range(a, core, 4830):
            if gcd(1 + BASE * t, core) != 1:
                continue
            counts["admissible"] += total_lifts
            if excluded(t, old):
                prior_lifts = total_lifts
            else:
                binary_hits = 4 * (t % 46 == 87 % 46) + (t % 38 == 133 % 38)
                prior_lifts = 28 * binary_hits + (8 - binary_hits) * (t % 330 == 6237 % 330)
            counts["prior"] += prior_lifts
            if excluded(t, new):
                counts["new_hits"] += total_lifts
                counts["overlap"] += prior_lifts
                counts["increment"] += total_lifts - prior_lifts
    assert counts["new_hits"] == counts["increment"] + counts["overlap"]
    counts["left"] = counts["admissible"] - counts["prior"] - counts["increment"]
    return period, dict(counts)


def verify_divisor(branch, old, novel):
    # Every lift of the six cofactor classes has both starting congruences.
    assert CRT_STEP % lcm(57, 115) == 0
    assert all((12 + 75 * m) % 57 == 0 and (12 + 75 * m) % 115 == 87 for m in branch)

    # Five rows from OddIndexCover apply at this period, for either parity.
    period = lcm(57, 115, 11)
    old = exclusions([(d, a) for d, a in old if period % d == 0])
    novel = exclusions([(d, a) for d, a in novel if period % d == 0])
    for t in range(0, period, 57):
        if t % 115 != 87 or t % 11 == 0:
            continue
        p = 1 + BASE * t
        assert p % 23 == 6 and t > 0
        if p % 11 == 0:
            assert t % 11 == 9 and p > 11
        else:
            assert excluded(t, old) or excluded(t, novel), t


def even_core_classes(base, branch, old, new):
    # All earlier pair rows, prime exclusions at this period, the cofactor
    # rows up through CrossModulus and the old overlap rules used above.
    assert all(COFACTOR_PERIOD % d == 0 for d, _ in old + new)
    _, pairs = load_covers()
    assert sum(map(len, pairs.values())) == 872

    @lru_cache(maxsize=None)
    def applicable(radical):
        return exclusions([(d * m, d * a) for d, rows in pairs.items() if radical % d == 0
                           for m, a in rows])

    radical = prod(U)
    assert all(COFACTOR_PERIOD % (d * m) == 0 for d, rows in pairs.items() for m, _ in rows)
    old, new = exclusions(old), exclusions(new)
    for m in sorted(branch):
        for t in range(12 + 75 * m, COFACTOR_PERIOD, CRT_STEP):
            if t % 2 or t % 4830 not in base or gcd(1 + BASE * t, MODULUS) != 1:
                continue
            if excluded(t, old) or excluded(t, applicable(gcd(t, radical))):
                continue
            survives = not excluded(t, new)
            if survives:
                assert t % 1254 == 0 and t % 43 in (0, 20)
            yield m, t, survives


def even_count(base, branch, old, new):
    lift_step = COFACTOR_PERIOD // 75
    lift_count = FULL_PERIOD // COFACTOR_PERIOD
    rules = [(d, r, gcd(d, lift_step)) for d, r in REMAINING]
    assert all(d % 5 == 0 for d, _, _ in rules)
    assert len({r % 5 for _, r in REMAINING}) == len(REMAINING)
    assert all(lift_count % (d // g) == 0 for d, _, g in rules)
    before, after = Counter(), Counter()
    for m, t, survives in even_core_classes(base, branch, old, new):
        n = (t - 12) // 75
        weight = lift_count - sum(lift_count // (d // g)
                                  for d, r, g in rules if n % g == r % g)
        before[m] += weight
        if survives:
            after[m] += weight
    return FULL_PERIOD, {m: (before[m], after[m]) for m in sorted(branch)}


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="emit verified coefficient rows for Lean")
    args = parser.parse_args()
    new = new_rows()
    if args.json:
        print(json.dumps(new))
        return

    original = verify345()["surviving_mod345"]
    five = certificates_from_lean("SierpinskiOddSeven", 5)
    base = {t for t in range(4830) if t % 345 in original and not hits(t, five)}
    assert len(base) == 82
    assert {t for t in base if t % 345 == 87 and t % 2 == 0} == {1812, 3192, 4572}

    prior_index = certificates_from_lean("SierpinskiOddIndexCover", 10)
    gap19 = [interpolate_row(*row) for row in GAP19]

    # Count only identities that cover entire classes of the stated period.
    for modulus, expected in ((4830, 64), (24150, 260)):
        complete_rows = [row for row in new + gap19 if modulus % row["period"] == 0]
        remaining = sum(t % 4830 in base and not hits(t, complete_rows) for t in range(modulus))
        assert remaining == expected
        print(f"Global necessary classes modulo {modulus}: {remaining}")
    prior = residue_pairs(prior_index + gap19)
    new_pairs = residue_pairs(new)
    branch = lean_list("SierpinskiOddThree", "residues")
    verify_divisor(branch, prior, new_pairs)
    print("Verified 11 | t for both parities on the prime p = 6 mod 23 branch without a decomposition.")
    assert {t for t in range(25) if t % 5 == 3 and not hits(t, new + gap19)} == {3}

    # The older three global rows contribute only at odd t.
    prior_three = certificates_from_lean("SierpinskiOddThreePositive", 3)
    assert all(row["period"] % 2 == 0 and row["residue"] % 2 == 1 for row in prior_three)
    period, counts = global_count(base, prior + residue_pairs(prior_three), new_pairs)
    print("82-class projection, common period", period, counts)
    period, even = even_count(base, branch, prior, new_pairs)
    print("Even p = 6 mod 23, common period", period, "before/after by cofactor class", even)
    print("Even totals", tuple(map(sum, zip(*even.values()))))


if __name__ == "__main__":
    main()
