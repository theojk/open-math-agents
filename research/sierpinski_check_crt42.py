#!/usr/bin/env python3
"""Verify structural Type II coverage on the projected 42 progressions."""

from functools import lru_cache
from math import gcd, isqrt

from sierpinski_check_adaptive42 import check_fractions, quotient_specs
from sierpinski_check_reciprocal19 import type_ii


STEP = 11_695_320
PERIOD = 24_035
CLASSES = (7746, 18604, 22376, 23421)
EXCEPTIONAL = (131_334_986, 221_946_936)

DIVISOR_ROWS = (
    (29, 1, 1), (29, 1, 2), (29, 1, 3), (29, 2, 1),
    (11339, 7, 27), (11339, 27, 7),
    (129, 1, 2), (129, 2, 1), (344, 1, 23), (344, 23, 1),
    (774, 5, 31), (774, 31, 5), (989, 2, 11), (989, 3, 11), (989, 11, 2),
    (2924, 3, 65), (2924, 65, 3), (5719, 1, 104),
)
TYPE_I_ROWS = ((7310, 731, 31619), (13545, 387, 314), (13545, 387, 16694),
               (15295, 161, 454))
LITERAL_FACTORS = (
    (29, 30), (69, 406), (1449, 58), (1904, 165),
    (44, 387), (129, 130), (494, 387), (989, 18),
    (1449, 86), (2924, 64467), (8729, 450),
)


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


def check_small_divisors():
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


@lru_cache(None)
def square_divisors(h):
    small = [d for d in range(1, isqrt(h*h) + 1) if h*h % d == 0]
    return sorted(set(small + [h*h//d for d in small]))


def square_cover(p, shift, g, h, reciprocal=False):
    numerator = g*p+1 if reciprocal else p+g
    increment = g*shift if reciprocal else shift
    if shift % g or gcd(g, p) > 1 or numerator % (5*h) or increment % (5*h*g):
        return False
    x, y = numerator//5, numerator//(5*h)
    for u in square_divisors(h):
        for j in range(3):
            d = u*y**j
            if (x+d) % g == 0:
                first, scale = (p*x, 1) if reciprocal else (x, p)
                check_fractions(p, (first, scale*(x+d)//g, scale*(x+x*x//d)//g))
                return True
            if not reciprocal and (5*d+1) % g == 0:
                check_fractions(p, (x, (p*x+x*x//d)//g, (p*x+p*p*d)//g))
                return True
    return False


def cover(n, period, test_primes):
    p, shift = 1 + STEP*n, STEP*period
    for q in test_primes:
        assert q > 1 and all(q % d for d in range(2, isqrt(q) + 1))
        assert shift % q == 0 and p > q
        if p % q == 0:
            return True
        if any(shift % (b*q) == 0 and a % (b*q) == 0 and q % m != 1
               for a, b, m in quotient_specs(p)):
            return True
    for d, r, h in DIVISOR_ROWS:
        assert (d+1) % (5*r*h) == 0
        if h*shift % d == 0 and (h*p+r) % d == 0:
            type_ii(p, r, h, d)
            return True
    for m, r, d in TYPE_I_ROWS:
        assert m % (5*r) == (m*r+1) % d == 0
        if shift % m == (p+d) % m == 0:
            k, s, w = (m*r+1)//d, (((m*r+1)//d)*p+1)//m, m//(5*r)
            h = (p+d)//m
            assert 5*w*r*s == k*p+1 and r+s == k*h
            check_fractions(p, (p*w*r*s, w*h*r, w*h*s))
            return True
    if shift % 430 == (p+29) % 430 == 0:
        w = (p+29)//430
        check_fractions(p, (86*w, 3*p*w, 258*p*w))
        return True
    return any(square_cover(p, shift, g, h) for g, h in LITERAL_FACTORS) or (
        square_cover(p, shift, 29, 6*43, reciprocal=True)
    )


def check_lifts():
    # The six earlier five-cofactor templates cover all other lifts mod 25.
    m0 = 5*PERIOD
    assert (42*m0) % 75 == 0 and STEP*m0 % 125 == 0
    assert STEP*m0 % 20_884_500 == 0
    seeds = []
    for n in (7746, 23421):
        for a in range(n, m0, PERIOD):
            assert (1+STEP*a+4) % 25 == 0
            assert (42*a % 75 == 12) == (a % 25 == 11)
            assert ((1+STEP*a) % 20_884_500 == 3_341_521) == (a % 25 == 11)
            if a % 25 == 11:
                seeds.append(a)
    assert seeds == [103_886, 119_561]
    print(f"Modulus {m0}, five-cofactor survivors {seeds}.")

    m1 = 2*29*m0
    lift1 = [a for seed in seeds for a in range(seed, m1, m0)
             if not cover(a, m1, (29,))]
    assert lift1 == [5_872_286]
    print(f"Modulus {m1}, unresolved residues {lift1}.")
    m2 = 43*m1
    lift2 = sorted(a for seed in lift1 for a in range(seed, m2, m1)
                   if not cover(a, m2, (29, 43)))
    assert tuple(lift2) == EXCEPTIONAL
    assert all(a % PERIOD == 7746 and gcd(a, m2) > 1 for a in lift2)
    print(f"Modulus {m2}, unresolved residues {lift2}; every other lift covered.")


def check_gap19_lifts():
    period = 299_716_450
    delta = STEP*period//20
    assert 20*delta == STEP*period
    for a, k23, k37 in ((131_334_986, 11, 30), (221_946_936, 0, 34)):
        q0 = (20 + STEP*a)//20
        assert 20*q0 == 20 + STEP*a
        assert gcd(delta, 529) == 23 and gcd(delta, 37) == 1
        covered = 0
        for k in range(23*37):
            q = q0 + delta*k
            p, x = 20*q-19, 4*q
            assert p % 19 == 2 and q % 23 == 0
            assert (q % 529 == 0) == (k % 23 == k23)
            assert (q % 37 == 0) == (k % 37 == k37)
            if q % 529 == 0:
                d = 8*23**4
                assert x*x % d == 0
                y, yr = divmod(p*x + x*x//d, 19)
                z, zr = divmod(p*x + p*p*d, 19)
                assert yr == zr == 0
                check_fractions(p, (x, y, z))
            if q % 37 == 0:
                check_fractions(p, (x, 2*p*x, 2*p*x//37))
            if q % 529 == 0 or q % 37 == 0:
                covered += 1
        assert covered == 59
    print("Gap 19 covers 59 of 851 lifts for each of the two remaining classes.")


def main():
    assert __debug__, "Run with Python assertions enabled"
    check_small_divisors()
    check_lifts()
    check_gap19_lifts()


if __name__ == "__main__":
    main()
