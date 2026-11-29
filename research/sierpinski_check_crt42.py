#!/usr/bin/env python3
"""Verify structural Type II coverage on the projected 42 progressions."""

from math import gcd

from sierpinski_check_reciprocal19 import type_ii


STEP = 11_695_320
PERIOD = 24_035
CLASSES = (7746, 18604, 22376, 23421)


def divisor_progressions(d):
    """Return n-residues modulo d/gcd(d, STEP*h) for every viable (r,h)."""
    bound = (d + 1) // 5
    for r in range(1, bound + 1):
        for h in range(1, bound // r + 1):
            g = gcd(d, STEP*h)
            if bound % (r*h) or (r+h) % g:
                continue
            modulus = d // g
            residue = (-(r+h)//g * pow(STEP*h//g, -1, modulus)) % modulus
            yield r, h, residue, modulus


def main():
    expected = {299: (18604, 22376), 399: ()}
    for d, covered in expected.items():
        rows = [(r, h, a, m) for r, h, a, m in divisor_progressions(d)]
        assert PERIOD % 23 == PERIOD % 19 == 0
        assert all(PERIOD % m == 0 for _, _, _, m in rows)
        found = []
        for n in CLASSES:
            witnesses = [(r, h) for r, h, a, m in rows if n % m == a]
            for r, h in witnesses:
                type_ii(1 + STEP*n, r, h, d)
            if witnesses:
                found.append(n)
        assert tuple(found) == covered
        print(f"d={d}, covered classes {tuple(found)}, parameter rows {rows}")


if __name__ == "__main__":
    main()
