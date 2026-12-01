#!/usr/bin/env python3
"""Verify the quartic certificates and the necessary divisors of v."""

from sierpinski_check_prime_factor_cover import LIFT115, M, MOD23, check_certificate, representative


def check_gap19_rows():
    roots = ((5, 16), (3, 14), (6, 13), (9, 15), (4, 10))
    for row, residues in enumerate(roots):
        for residue in residues:
            # Cross-multiplication gives polynomials of degree at most 22.
            # Thirty distinct points suffice for identity over the rationals.
            first = residue if residue % 2 == 0 else residue + 19
            for v in range(first, first + 30 * 38, 38):
                p, x = 5 * v**4 + 1, v**4 + 4
                plus, minus = v*v + 2*v + 2, v*v - 2*v + 2
                a, b = plus // 2, minus // 2
                assert 4*a*b == x
                numerator, denominator, y_scale, z_scale = (
                    (v*v-2*v+4, 19, p*plus, p*plus*b),
                    (v*v+2*v+4, 19, p*minus, p*minus*a),
                    (v*v+2, 19, 2*p*plus, 2*p*minus),
                    (5*v*v-6*v+10, 38, p*a, 4*p*b),
                    (5*v*v+6*v+10, 38, p*b, 4*p*a),
                )[row]
                factor, remainder = divmod(numerator, denominator)
                y, z = factor*y_scale, factor*z_scale
                assert remainder == 0 and min(x, y, z) > 0
                assert 5*x*y*z == p*(x*y+x*z+y*z)

    gap_roots = {r for pair in roots for r in pair}
    earlier_exceptions = {1, 2, 4, 5, 7, 8, 10, 11, 12}
    survivors = set()
    for w in range(19):
        v = 9282*w
        p = 1 + 5*v**4
        if v % 19 in gap_roots or p % 19 not in earlier_exceptions:
            continue
        if p % 19 == 5:
            assert (p+14) % (15*19) == 0 and 19 % 7 != 1
            continue
        survivors.add(v % 19)
    assert survivors == {0}
    print("All five identities checked. The prime case requires 19 dividing v if no decomposition exists.")


def check_mod23():
    coefficient, remainder = divmod(9282**4, M//5)
    assert remainder == 0 and coefficient % 5 == 3
    survivors, lifted = set(), set()
    for w in range(115):
        v = 9282*w
        p, t = 1 + 5*v**4, coefficient*w**4
        assert p == 1 + M*t
        residue = p % 23
        if residue == 0:
            continue  # The prime would have to be 23, outside the base progression.
        if residue in MOD23:
            check_certificate(representative(residue, 23), 23*M, MOD23[residue])
        elif t % 115 in LIFT115:
            a = t % 115
            check_certificate(1+M*a, 115*M, LIFT115[a])
            lifted.add(a)
        else:
            survivors.add(v % 23)
    assert lifted == {18, 110} and survivors == {0}
    assert 9282*19*23 == 4056234
    print("Modulo 115 the two extra rows cover 18 and 110. Any prime counterexample of this shape requires 4056234 dividing v.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    check_gap19_rows()
    check_mod23()
