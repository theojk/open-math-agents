#!/usr/bin/env python3
"""Verify the global gcd restriction and emit the polynomial rows for cc2."""

from argparse import ArgumentParser
import json
from math import gcd, lcm, prod

from sierpinski_check_factor_pairs import BASE, SOURCE, TYPE_I, canonical, identity
from sierpinski_check_pair_support import load_covers, minima, subsets
from sierpinski_check_prime_factor_cover import LIFT115, M, MOD23, check_certificate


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


def coprime_triple_products():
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
    coprime = {tuple(sorted(triple)) for triple in triples if gcd(prod(triple), 345) == 1}
    assert coprime == {(2, 7, 11), (2, 7, 19), (2, 11, 19), (7, 11, 19)}
    return sorted(map(prod, coprime))


def pair_period15_rows():
    covers = json.loads(SOURCE.read_text())
    rows = []
    for d, expected in ((14, [8, 13]), (22, [1, 11]), (77, [1, 11])):
        assert gcd(d, 15) == 1
        residues = [r for r in range(15) if r % 3 != 0 and d * r % 5 == 2]
        assert residues == expected
        old_rows = [row for stage in covers[str(d)]["stages"]
                    for row in stage["rows"] if row["l"] == 15]
        assert sorted(row["j"] for row in old_rows) == residues
        for old in sorted(old_rows, key=lambda row: row["j"]):
            r = old["j"]
            # t/d = r + 15*j, so the same coefficients apply at base M.
            row = checked_row(15 * d, r * d, old["type"], [tuple(map(int, p)) for p in old["poly"]])
            rows.append({"factor": d, "cofactor_residue": r, **row})
    return rows


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert M == BASE == 278_460
    mod23, lift115, survivors, minimum_p = mod23_and_lifts()
    triples = coprime_triple_products()
    pair_rows = pair_period15_rows()
    assert all(any(triple % row["factor"] == 0 for row in pair_rows) for triple in triples)
    assert [a for a in survivors if gcd(a, 5) == 1] == [87, 112]
    assert all(a % 5 == 2 for a in (87, 112))

    # Independently test the coprime branch over one full joint period.
    period = lcm(345, *triples, *(row["period"] for row in pair_rows))
    assert period == 1_009_470
    for t in range(period):
        if gcd(t, 345) == 1 and t % 115 in survivors and any(t % n == 0 for n in triples):
            assert hits(t, pair_rows), t

    admissible = [a for a in range(345)
                  if gcd(a, 345) > 1 and (a % 23 == 0 or a % 115 in survivors)]
    assert len(admissible) == 20 and admissible[0] == 0  # t = 0 itself gives p = 1.
    return {
        "base": M,
        "mod23": mod23,
        "lift115": lift115,
        "pair_period15": pair_rows,
        "prime_exclusion": {"period": 23, "residue": 1, "divisor": 23, "minimum_p": minimum_p},
        "surviving_mod115_when_23_not_dvd_t": survivors,
        "admissible_mod345": admissible,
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
        print("Admissible t modulo 345", result["admissible_mod345"])


if __name__ == "__main__":
    main()
