#!/usr/bin/env python3
"""Verify the d=437 base cover, the 37/29 lift, and its finite cases."""

from fractions import Fraction
import json
from math import gcd, prod

from sierpinski_check_factor_pairs import BASE, SOURCE, TYPE_I, identity, proper_divisor


B = BASE * 437
CHECKPOINT = SOURCE.with_name("sierpinski_437_37_29.json")
BASE_PRIMES = (2, 3, 5, 7, 11, 43)
BASE_REMAIN = [39139, 83029, 89959]
LIFTS = (
    (37, 3675210, 29, 105, [189289, 1727749, 2069629]),
    (29, 106581090, 7, 81, [24120889, 77368699]),
)
FINITE_FACTORS = {29: 37, 37: 59}


def check_identity(kind, p, params):
    identity(kind, p, params)
    # Evaluate the unit fractions directly at the least representative.
    r, s, _, h, w = (f[0] for f in params)
    n = p[0]
    x, y, z = w * r * s, w * h * r, w * h * s
    if kind in TYPE_I:
        x *= n
    else:
        y, z = n * y, n * z
    assert Fraction(1, x) + Fraction(1, y) + Fraction(1, z) == Fraction(5, n)


def check_rows(rows, modulus):
    classes = {}
    for row in rows:
        period, residue = row["l"], row["j"]
        assert 0 <= residue < period and modulus % period == 0
        params = [tuple(map(int, f)) for f in row["poly"]]
        assert len(params) == 5
        check_identity(row["type"], (1 + B * residue, B * period), params)
        classes.setdefault(period, set()).add(residue)
    return classes


def check_base(data):
    modulus = prod(BASE_PRIMES)
    assert modulus == 99330
    assert tuple(stage["q"] for stage in data["stages"]) == BASE_PRIMES
    classes = {}
    stage_modulus = 1
    for stage in data["stages"]:
        stage_modulus *= stage["q"]
        assert stage_modulus == stage["M"]
        for period, residues in check_rows(stage["rows"], stage_modulus).items():
            classes.setdefault(period, set()).update(residues)

    # Sieve the entire joint modulus to check the original base independently.
    remain = [r for r in range(modulus)
              if gcd(r * (1 + B * r), modulus) == 1
              and all(r % m not in residues for m, residues in classes.items())]
    assert remain == data["stages"][-1]["remain"] == BASE_REMAIN

    assert set(map(int, data["finite"])) == set(BASE_PRIMES)
    for key, witness in data["finite"].items():
        p = 1 + B * int(key)
        check_identity(witness["kind"], (p,), [(witness[k], 0, 0) for k in "rskhw"])
    return modulus, remain


def check_lifts(modulus, remain, stages):
    assert len(stages) == len(LIFTS)
    for stage, (q, new_modulus, forbidden, count, expected) in zip(stages, LIFTS):
        assert stage["q"] == q and stage["M"] == new_modulus == modulus * q
        assert (-pow(B, -1, q)) % q == forbidden

        # Solve R = a (mod modulus), R = b (mod q) by CRT.
        inverse = pow(modulus, -1, q)
        candidates = {a + modulus * (((b - a) * inverse) % q)
                      for a in remain for b in range(1, q) if b != forbidden}
        assert len(candidates) == count
        classes = check_rows(stage["rows"], new_modulus)
        remain = sorted(r for r in candidates
                        if all(r % m not in residues for m, residues in classes.items()))
        assert remain == stage["remain"] == expected
        print(f"q={q}: {len(stage['rows'])} rows, {count} compatible lifts, "
              f"remaining modulo {new_modulus}: {remain}")
        modulus = new_modulus
    return remain


def main():
    assert all(1 < q < 1 + B and proper_divisor(q) is None
               for q in (*BASE_PRIMES, *FINITE_FACTORS))
    base = json.loads(SOURCE.read_text())["437"]
    modulus, remain = check_base(base)
    print(f"Base classes modulo {modulus}: {remain}")

    stages = json.loads(CHECKPOINT.read_text())
    assert set(FINITE_FACTORS) == {lift[0] for lift in LIFTS}
    remain = check_lifts(modulus, remain, stages)
    assert [r % (modulus * 29) for r in remain] == [1076329, 2473879]
    assert [(r % modulus, r % 37, r % 29) for r in remain] == [
        (83029, 34, 23), (89959, 34, 5),
    ]

    for r, divisor in FINITE_FACTORS.items():
        p = 1 + B * r
        assert 1 < divisor < p and p % divisor == 0
        print(f"R={r}: p={p}={divisor}*{p // divisor}")


if __name__ == "__main__":
    main()
