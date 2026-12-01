#!/usr/bin/env python3
"""Verify the global restriction modulo 345 and emit the polynomial rows for cc2."""

from argparse import ArgumentParser
import json
from math import gcd, lcm, prod

from sierpinski_check_factor_pairs import BASE, SOURCE, TYPE_I, canonical, identity
from sierpinski_check_pair_support import load_covers, minima, subsets
from sierpinski_check_prime_factor_cover import LIFT115, M, MOD23, check_certificate


DIRECT_PAIR_KEYS = (
    (6, 5, 1), (6, 5, 4),
    (14, 5, 1), (14, 5, 4), (14, 15, 8), (14, 15, 13),
    (21, 5, 1), (21, 5, 4),
    (33, 5, 2), (33, 5, 3),
    (209, 15, 8), (209, 15, 13),
    (437, 5, 2), (437, 5, 3), (437, 15, 1), (437, 15, 11),
)


def checked_row(period, residue, kind, polys):
    assert 0 <= residue < period
    polys = [canonical(poly) for poly in polys]
    assert len(polys) == 5
    padded = [poly + (0,) * (3 - len(poly)) for poly in polys]
    identity(kind, (1 + M * residue, M * period), padded)
    return {
        "period": period, "residue": residue, "typeI": kind in TYPE_I,
        **dict(zip("rskhw", polys)),
    }


def quadratic(y0, y1, y2):
    c2, remainder = divmod(y2 - 2 * y1 + y0, 2)
    assert remainder == 0
    return y0, y1 - y0 - c2, c2


def interpolate_row(period, residue, certificate):
    # The old formulas have fixed divisors and degree at most two in j.
    # Start at the least representative, then verify the identities in Z[j].
    samples = [check_certificate(1 + M * (residue + period * j), M * period, certificate)
               for j in range(3)]
    polys = [quadratic(*values) for values in zip(*samples)]
    return checked_row(period, residue, certificate[0], polys)


def hits(t, rows):
    return any(t % row["period"] == row["residue"] for row in rows)


def mod23_and_lifts():
    mod23 = [interpolate_row(23, a, MOD23[p_residue]) for a in range(23)
             if (p_residue := (1 + M * a) % 23) in MOD23]
    assert len(mod23) == len(MOD23) == 19
    assert {a for a in range(23) if (1 + M * a) % 23 == 0} == {1}
    # For t = 1 + 23*j, the constant and slope of p are multiples of 23.
    minimum_p = 1 + M
    assert minimum_p > 23 and minimum_p % 23 == 0 and (M * 23) % 23 == 0
    assert {a for a in range(23) if not hits(a, mod23)} == {0, 1, 18, 20}

    lift115 = [interpolate_row(115, a, cert) for a, cert in sorted(LIFT115.items())]
    assert len(lift115) == 7 and all(a % 23 in (18, 20) for a in LIFT115)
    survivors = [a for a in range(115) if a % 23 in (18, 20) and not hits(a, lift115)]
    assert survivors == [20, 87, 112]
    return mod23, lift115, survivors, minimum_p


def minimal_triple_products():
    # Recompute the 38 minimal supports from the existing pair moduli.
    blockers, _ = load_covers()
    passing = set()
    for support in subsets(set().union(*blockers.values())):
        radical = prod(support)
        active = [d for d in blockers if radical % d == 0]
        if active and all(gcd(radical // d, prod(blockers[d])) > 1 for d in active):
            passing.add(support)
    triples = minima(passing)
    assert len(triples) == 38 and all(len(triple) == 3 for triple in triples)
    products = sorted(map(prod, triples))
    assert len(set(products)) == 38
    return products


def checked_pair_row(d, old):
    # t/d = j + m*k, so the same coefficients apply at base M.
    m, j = old["l"], old["j"]
    polys = [tuple(map(int, poly)) for poly in old["poly"]]
    row = checked_row(d * m, d * j, old["type"], polys)
    return {"factor": d, "cofactor_residue": j, **row}


def pair_period15_rows(covers):
    rows = []
    for d, expected in ((14, [8, 13]), (22, [1, 11]), (77, [1, 11])):
        assert gcd(d, 15) == 1
        residues = [r for r in range(15) if r % 3 != 0 and d * r % 5 == 2]
        assert residues == expected
        old_rows = [row for stage in covers[str(d)]["stages"]
                    for row in stage["rows"] if row["l"] == 15]
        assert sorted(row["j"] for row in old_rows) == residues
        rows.extend(checked_pair_row(d, old) for old in sorted(old_rows, key=lambda row: row["j"]))
    return rows


def direct_pair_rows(covers):
    assert len(set(DIRECT_PAIR_KEYS)) == len(DIRECT_PAIR_KEYS) == 16
    rows = []
    for d, m, j in DIRECT_PAIR_KEYS:
        assert 345 % m == 0 and gcd(d, m) == 1
        matches = [row for stage in covers[str(d)]["stages"] for row in stage["rows"]
                   if (row["l"], row["j"]) == (m, j)]
        assert len(matches) == 1, (d, m, j)
        rows.append(checked_pair_row(d, matches[0]))
    return rows


def direct_exclusion(prefiltered, triples, rows):
    # Each cell records a residue of t and a guaranteed divisor of t.
    cells = {(a, lcm(z, gcd(345, a))) for z in triples for a in prefiltered
             if a % gcd(z, 345) == 0}
    cell_count = len(cells)
    assert cell_count == 295
    for row in rows:
        d = row["factor"]
        m = row["period"] // d
        dj = row["residue"]
        cells = {(a, multiple) for a, multiple in cells
                 if not (multiple % d == 0 and (a - dj) % m == 0)}
    surviving = sorted({a for a, _ in cells})
    assert surviving == [0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342]
    return cell_count, surviving


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert M == BASE == 278_460
    mod23, lift115, survivors, minimum_p = mod23_and_lifts()
    triples = minimal_triple_products()
    coprime = [z for z in triples if gcd(z, 345) == 1]
    assert set(coprime) == {2 * 7 * 11, 2 * 7 * 19, 2 * 11 * 19, 7 * 11 * 19}
    covers = json.loads(SOURCE.read_text())
    pair_rows = pair_period15_rows(covers)
    assert all(any(z % row["factor"] == 0 for row in pair_rows) for z in coprime)
    assert [a for a in survivors if gcd(a, 5) == 1] == [87, 112]
    assert all(a % 5 == 2 for a in (87, 112))

    # Independently test the coprime branch over one full joint period.
    period = lcm(345, *coprime, *(row["period"] for row in pair_rows))
    assert period == 1_009_470
    for t in range(period):
        if gcd(t, 345) == 1 and t % 115 in survivors and any(t % z == 0 for z in coprime):
            assert hits(t, pair_rows), t

    prefiltered = [a for a in range(345) if a % 23 == 0 or a % 115 in survivors]
    assert len(prefiltered) == 24
    admissible = [a for a in prefiltered if gcd(a, 345) > 1]
    assert len(admissible) == 20 and admissible[0] == 0  # t = 0 itself gives p = 1.
    direct_rows = direct_pair_rows(covers)
    cell_count, surviving_mod345 = direct_exclusion(prefiltered, triples, direct_rows)
    assert set(surviving_mod345) <= set(admissible)
    return {
        "base": M,
        "mod23": mod23,
        "lift115": lift115,
        "pair_period15": pair_rows,
        "prime_exclusion": {"period": 23, "residue": 1, "divisor": 23, "minimum_p": minimum_p},
        "surviving_mod115_when_23_not_dvd_t": survivors,
        "admissible_mod345": admissible,
        "direct_pair_rows": direct_rows,
        "direct_cell_count": cell_count,
        "surviving_mod345": surviving_mod345,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="emit the verified coefficient rows as JSON")
    args = parser.parse_args()
    result = verify()
    if args.json:
        print(json.dumps(result, separators=(",", ":")))
    else:
        print("Verified 19 MOD23 rows, seven LIFT115 rows and six period-15 pair rows for j >= 0.")
        print("Modulo 115 when 23 does not divide t", result["surviving_mod115_when_23_not_dvd_t"])
        print("Admissible t modulo 345 after the gcd restriction", result["admissible_mod345"])
        print(f"Checked {result['direct_cell_count']} cells against 16 verified direct pair rows.")
        print("Surviving t modulo 345", result["surviving_mod345"])


if __name__ == "__main__":
    main()
