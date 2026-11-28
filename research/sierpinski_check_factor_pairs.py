#!/usr/bin/env python3
"""Check monomial certificates and staged covers using only integer arithmetic."""
from hashlib import sha256
from itertools import zip_longest
import json
from math import gcd, isqrt
from pathlib import Path

BASE = 278460
SOURCE = Path(__file__).with_name("sierpinski_factor_pair_candidates.json")
FACTORS = {6, 10, 14, 22, 38, 15, 21, 33, 57, 35, 55, 95, 77, 133, 209, 437}
TYPE_I = {"fixed I", "affine I", "variable r, I", "variable w, I", "I"}
TYPE_II = {"fixed II", "affine II", "variable k, II", "II"}


def canonical(values):
    values = list(values)
    while len(values) > 1 and not values[-1]:
        values.pop()
    return tuple(values)


def add(a, b):
    return canonical(x + y for x, y in zip_longest(a, b, fillvalue=0))


def mul(*factors):
    result = (1,)
    for f in factors:
        coefficients = [0] * (len(result) + len(f) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(f):
                coefficients[i + j] += x * y
        result = canonical(coefficients)
    return result


def identity(kind, p, params):
    assert kind in TYPE_I | TYPE_II
    for f in params:
        assert len(f) == 3 and all(type(c) is int and c >= 0 for c in f)
        assert f[0] > 0
    r, s, k, h, w = map(canonical, params)
    assert k[0] % 5 == 4 and all(c % 5 == 0 for c in k[1:])
    assert add(r, s) == mul(k, h)
    if kind in TYPE_I:
        assert mul((5,), w, r, s) == add(mul(k, p), (1,))
        x, y, z = mul(p, w, r, s), mul(w, h, r), mul(w, h, s)
    else:
        assert mul((5,), w, r, s) == add(p, k)
        x, y, z = mul(w, r, s), mul(p, w, h, r), mul(p, w, h, s)
    assert mul((5,), x, y, z) == mul(p, add(add(mul(x, y), mul(x, z)), mul(y, z)))


def proper_divisor(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), None)


def lift_candidates(B, M, parent, ell):
    return {j for a in parent for d in range(ell)
            if (j := a + M*d) % ell and (1 + B*j) % ell}


def audit_cover(B, data):
    M, parent = 1, [0]
    rule_count = 0
    visited = set()
    for st in data["stages"]:
        ell = st["q"]
        assert ell > 1 and proper_divisor(ell) is None and ell < 1 + B
        assert ell not in visited and st["M"] == M * ell
        visited.add(ell)
        S = lift_candidates(B, M, parent, ell)
        M *= ell
        for row in st["rows"]:
            l, j = row["l"], row["j"]
            assert 0 <= j < l and M % l == 0
            raw = row["poly"]
            assert len(raw) == 5
            coeffs = [[int(c) for c in f] for f in raw]
            identity(row["type"], (1+B*j, B*l), coeffs)
        pending = sorted(a for a in S if not any(a % row["l"] == row["j"]
                                               for row in st["rows"]))
        assert pending == st["remain"], (ell, pending, st["remain"])
        parent = pending
        rule_count += len(st["rows"])
    finite = data["finite"]
    assert set(map(int, finite)) == visited
    primes, composites = [], []
    for key, w in finite.items():
        R = int(key)
        p = 1 + B*R
        actual = proper_divisor(p)
        if "proper_divisor" in w:
            d = w["proper_divisor"]
            assert 1 < d < p and p % d == 0
        else:
            identity(w["kind"], (p,), [[w[s], 0, 0] for s in "rskhw"])
        (primes if actual is None else composites).append(R)
    return M, rule_count, sorted(primes), sorted(composites), parent


def main():
    raw = SOURCE.read_bytes()
    data = json.loads(raw)
    assert set(map(int, data)) == FACTORS
    rule_count = 0
    for key, cover in data.items():
        factor = int(key)
        modulus, count, _, _, remaining = audit_cover(BASE * factor, cover)
        assert gcd(factor, modulus) == 1
        expected = [39139, 83029, 89959] if factor == 437 else []
        assert remaining == expected
        rule_count += count
    # All products 19^a * 23^b modulo 301 can be reached starting from 1.
    residues = {1}
    pending = [1]
    while pending:
        residue = pending.pop()
        for factor in (19, 23):
            product = residue * factor % 301
            if product not in residues:
                residues.add(product)
                pending.append(product)
    last = data["437"]["stages"][-1]
    assert last["M"] % 301 == 0
    excluded = {r % 301 for r in last["remain"]}
    assert excluded == {9, 254, 261}
    assert residues.isdisjoint(excluded)
    print(f"Verified {rule_count} polynomial rows across {len(data)} factor pairs.")
    print("SHA-256", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
