#!/usr/bin/env python3
"""Intersect the joint support sieve with the cofactor-five theorems and positive residue covers."""

from argparse import ArgumentParser
from collections import defaultdict
from math import gcd, lcm, prod
from pathlib import Path
import re

from sierpinski_check_factor_pairs import add, identity
from sierpinski_check_global345 import hits, interpolate_row, verify as verify_global345
from sierpinski_check_joint_support import (
    BASE, MODULUS, POWERS, PROJECTED_PRIMES, PROJECTION_PERIOD, U,
    support_of, verify as verify_joint,
)
from sierpinski_check_pair_support import load_covers, minima, residue_witness, subsets


def lean_list(source, name):
    contents = Path(__file__).with_name(source + ".lean").read_text(encoding="utf-8")
    match = re.search(rf"def {name} : List ℕ := \[([\d, ]+)\]", contents)
    return set(map(int, match[1].split(",")))


REMAINING = ((5, 1), (125, 78), (15125, 7492), (11875, 7199), (95, 80))
RADICAL = prod(U)
COFACTOR_PERIOD = lcm(MODULUS, 75 * 1247)
FULL_PERIOD = lcm(COFACTOR_PERIOD, *(75 * d for d, _ in REMAINING))
CRT_STEP = 75 * 544939


def split_mod345(joint, rows):
    """Complete both possible coordinates modulo 3 when 3 is outside the support."""
    result = defaultdict(dict)
    for support, projections in joint.items():
        for a, t in projections.items():
            result[t % 345][support, a] = t
            if 3 in support:
                continue
            other = 3 - t % 3
            pins = [(q, r) for q in PROJECTED_PRIMES for r in range(q) if r != a % q]
            pins.extend((3, r) for r in range(3) if r != other)
            witness = residue_witness(support, U, POWERS, rows[support] + pins)
            if witness is not None:
                assert witness % PROJECTION_PERIOD == a and witness % 3 == other
                result[witness % 345][support, a] = witness
    return result


def cofactor_stages(candidates, grouped_rows, exceptions, exceptions38):
    """Scan the CRT classes modulo COFACTOR_PERIOD, then lift the 5-adic rules."""
    stages = [{} for _ in range(4)]
    counts = [0] * len(stages)
    by_radical = {(prod(s), a): s for s, a in candidates}
    lift_step = COFACTOR_PERIOD // 75
    lift_count = FULL_PERIOD // COFACTOR_PERIOD
    lift_inverse = pow(lift_step, -1, 125)
    assert all(d % 5 == 0 for d, _ in REMAINING)
    assert len({r % 5 for _, r in REMAINING}) == len(REMAINING)
    lift_exclusions = [(d, r, gcd(lift_step, d)) for d, r in REMAINING]
    assert all(lift_count % (d // h) == 0 for d, _, h in lift_exclusions)

    for a in sorted({a for _, a in candidates}):
        # Solve m mod 437 from t = 12 + 75*m and t = a mod 437.
        m437 = (a - 12) * pow(75, -1, 437) % 437
        for e in sorted(exceptions):
            m = e + 1247 * ((m437 - e) * pow(1247, -1, 437) % 437)
            start = 12 + 75 * m
            if start % PROJECTION_PERIOD != a:
                continue
            stage_count = 2
            if m % 19 in (12, 17) and m % 23 in (1, 9, 21):
                stage_count = 4 if m in exceptions38 else 3
            for t in range(start, COFACTOR_PERIOD, CRT_STEP):
                support = by_radical.get((gcd(t, RADICAL), a))
                if support is None or gcd(1 + BASE * t, MODULUS) != 1:
                    continue
                if any(t % d in forbidden for d, forbidden in grouped_rows[support]):
                    continue
                index = (t - 12) // 75
                key = support, a, m
                stages[0].setdefault(key, t)
                counts[0] += lift_count
                # The disjoint exclusions each forbid one lift class modulo d/h
                # when the fixed coordinate modulo h agrees.
                good = lift_count - sum(lift_count // (d // h)
                                        for d, r, h in lift_exclusions if (index - r) % h == 0)
                lifted = t + COFACTOR_PERIOD * ((3 - index) * lift_inverse % 125)
                assert good > 0 and all(((lifted - 12) // 75) % d != r for d, r in REMAINING)
                for stage in range(1, stage_count):
                    stages[stage].setdefault(key, lifted)
                    counts[stage] += good
    return stages, counts


def supports(entries):
    return {key[0] for key in entries}


def verify_odd_rows(step, residues, global_classes):
    # Coefficients of (r, v, k, h, w) in ascending powers of s.
    r, k = (35, 72), (1829, 7525, 7740)
    v = add(k, tuple(-c for c in r))
    rows = (
        ("I", (7381, 15480), (r, v, k, (1,), (43,)), (86, 45)),
        ("I", (581, 1840), ((184,), (6, 19), (19,), (10, 1), (2,)), (92, 87)),
        ("II", (1901, 6080), ((32,), (6, 19), (19,), (2, 1), (2,)), (304, 133)),
    )
    exclusions = []
    for kind, p, params, (period, residue) in rows:
        identity(kind, p, [poly + (0,) * (3 - len(poly)) for poly in params])
        start, stride = p
        assert 0 < start < stride and period == stride // gcd(BASE, stride)
        assert [t for t in range(period) if (1 + BASE*t) % stride == start] == [residue]
        exclusions.append((period, residue))

    modulus = lcm(step, *(period for period, _ in exclusions))
    assert modulus == 7_193_194_800 == 8 * step
    lifts = {a + j*step for a in residues for j in range(modulus // step)}
    assert len(lifts) == 24
    survivors = {t for t in lifts if all(t % period != a for period, a in exclusions)}
    assert survivors == {
        1_777_188_237, 2_655_427_137, 3_575_486_937,
        4_453_725_837, 6_252_024_537, 7_172_084_337,
    }

    seven_rows = [
        interpolate_row(7, 4, ("I", 49, 1, 69)),
        interpolate_row(7, 5, ("variable r, I", 1, 2, 49)),
        interpolate_row(14, 1, ("affine II", 7, 7, 104)),
        interpolate_row(805, 317, ("variable r, I", 1, 5, 2254)),
        interpolate_row(7, 3, ("affine II", 2, 1, 49)),
    ]
    odd_period = lcm(115, 2, *(row["period"] for row in seven_rows))
    assert odd_period == 1610
    odd = {t for t in range(odd_period) if t % 115 == 87 and t % 2 == 1}
    assert {t for t in odd if not hits(t, seven_rows)} == {777, 1007}

    final_period = lcm(modulus, odd_period)
    assert final_period == 50_352_363_600 == 56 * step
    expanded = {a + modulus*j for a in survivors for j in range(final_period // modulus)}
    remaining = {t for t in expanded if not hits(t, seven_rows)}
    assert len(remaining) == 12 and remaining == {t for t in expanded if t % 7 in (0, 6)}
    assert {j for j in range(56) if 857_128_437 + step*j in remaining} == {2, 10, 30, 38, 44, 52}

    global_period = lcm(345, *(row["period"] for row in seven_rows))
    global_lifts = [t for t in range(global_period) if t % 345 in global_classes]
    assert global_period == 4830 and len(global_lifts) == 168
    assert sum(not hits(t, seven_rows) for t in global_lifts) == 82


def verify():
    exceptions = lean_list("SierpinskiCofactorFiveProgressions", "exceptions")
    exceptions38 = lean_list("SierpinskiCrossModulus", "exceptions38")
    assert len(exceptions) == 15 and len(exceptions38) == 38
    assert all(m % 1247 in exceptions and m % 19 in (12, 17) and m % 23 in (1, 9, 21)
               for m in exceptions38)
    assert COFACTOR_PERIOD % CRT_STEP == 0 and CRT_STEP % PROJECTION_PERIOD == 0
    _, joint_stages, _ = verify_joint()
    joint = joint_stages[-1]
    _, pair_rows = load_covers()
    rows = {
        s: sorted({(m, d * r % m) for d, cover in pair_rows.items() if prod(s) % d == 0
                   for m, r in cover})
        for s in joint
    }
    grouped = {}
    for support, cover in rows.items():
        by_period = defaultdict(set)
        for period, residue in cover:
            by_period[period].add(residue)
        grouped[support] = sorted(by_period.items())

    before = split_mod345(joint, rows)
    assert sorted(before) == verify_global345()["surviving_mod345"]
    assert {a for a in before if a % 5 == 2} == {87, 207, 342}
    assert {a % 2185 for _, a in before[87]} == {1007}
    result = {a: cofactor_stages(before[a], grouped, exceptions, exceptions38)
              for a in (87, 207, 342)}
    for a, expected in {87: (48, 48, 48, 48, 40), 207: (120, 120, 120, 112, 112),
                        342: (86, 86, 86, 86, 34)}.items():
        assert tuple(len(supports(stage)) for stage in [before[a], *result[a][0]]) == expected
    for i, expected in enumerate((689, 689, 681, 645)):
        global_entries = [result[a][0][i] if a in result else entries
                          for a, entries in before.items()]
        assert len(set().union(*map(supports, global_entries))) == expected
    initial = set().union(*(supports(entries) for entries in before.values()))
    final = set().union(*(supports(result[a][0][-1] if a in result else entries)
                          for a, entries in before.items()))
    old_minima, new_minima = minima(initial), minima(final)
    assert old_minima - new_minima == set(map(frozenset, (
        (2, 3, 23), (3, 19, 29), (3, 11, 19), (3, 11, 29),
    )))
    assert new_minima - old_minima == {frozenset((3, 11, 19, 29))}
    assert sorted(map(len, new_minima)) == [3] * 25 + [4]
    assert {a % 2185 for _, a in before[207]} == {437, 1357, 2047}
    assert {a % 2185 for _, a, _ in result[207][0][2]} == {437, 2047}
    assert result[87][1] == [84_012_500, 66_537_900, 66_537_900, 25_417_260]
    assert {m for _, _, m in result[87][0][-1]} == {2577, 78615, 263466, 357421, 453561, 529599}
    for s, a, _ in result[87][0][-1]:
        assert (1 + BASE * a) % 29 == (1 if 29 in s else 5)
    possible = [s for s in subsets(set(U) - {5, 23}) if {3, 19} <= s]
    assert supports(before[87]) == {s for s in possible if 2 in s or 11 in s}
    assert supports(result[87][0][-1]) == {s for s in possible if 2 in s or {11, 29} <= s}
    # For odd t in class 87, t = 29412 + 32775*k and 11*29 divides t.
    k_mod_1247 = {(m - 392) // 437 for _, _, m in result[87][0][-1]}
    assert k_mod_1247 == {5, 179, 602, 817, 1037, 1211}
    step = 32775 * 1247 * 22
    residues = {(29412 + 32775*k) % step for k in range(1247 * 22)
                if k % 1247 in k_mod_1247 and k % 22 == 15 and (29412 + 32775*k) % 29 == 0}
    odd_witnesses = {t % step for t in result[87][0][-1].values() if t % 2}
    assert step == 899149350 and residues == odd_witnesses == {606203037, 857128437, 878038887}
    verify_odd_rows(step, residues, before)
    return before, result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", action="store_true",
                        help="emit a CRT representative for every final support and projection")
    args = parser.parse_args()
    before, result = verify()
    if args.witnesses:
        print("t_mod_345", "support", "t_mod_63365", "index_mod_544939",
              f"t_mod_{FULL_PERIOD}", sep="\t")
        for a, baseline in sorted(before.items()):
            entries = result[a][0][-1] if a in result else {
                (s, p, "-"): t for (s, p), t in baseline.items()
            }
            for (support, p, m), t in sorted(entries.items(), key=lambda row: row[1]):
                print(a, ",".join(map(str, sorted(support))), p, m, t, sep="\t")
        return

    print("Stages: joint, Residual15, Remaining, local restrictions, restrictions38")
    print("Residue mod 345, (supports, support/projection pairs, entries) at each stage")
    for a, baseline in sorted(before.items()):
        stages = result[a][0] if a in result else []
        print(a, [(len(supports(stage)), len({key[:2] for key in stage}), len(stage))
                  for stage in [baseline, *stages]])
        if a in result:
            print("Classes modulo", FULL_PERIOD, result[a][1])


if __name__ == "__main__":
    main()
