"""Check Pell factor transfers for p = 5*q**2 - 4 with exact arithmetic."""

from fractions import Fraction
from math import gcd


BASE = 278460
HEAD_PERIOD = BASE // 5


def pell_factors(q, d=1, v=1):
    assert q > 0 and d > 0 and v > 0 and v**2 == 5 * d**2 - 4
    p, h = 5 * q**2 - 4, 2 * d * v
    plus = 5 * (q + d)**2 + v**2
    minus = 5 * (q - d)**2 + v**2
    assert plus * minus == p**2 + 5 * h**2
    return p, h, plus, minus


def split(q, u, d=1, v=1):
    p, h, _, _ = pell_factors(q, d, v)
    return split_from_norm(p, u, h)


def split_from_norm(p, u, h):
    assert min(p, u, h) > 0
    complement, rem = divmod(p * p + 5 * h * h, u)
    assert rem == 0
    r, rem_r = divmod(p + u, 5 * h)
    s, rem_s = divmod(p + complement, 5 * h)
    assert rem_r == rem_s == 0 and min(r, s) > 0
    x, y, z = p * r * s, h * r, h * s
    assert Fraction(5, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z)
    return x, y, z


def variable_divisor(a):
    assert a > 0 and a % 4 == 3
    q = 1 + a * (5 * a + 1) // 2
    u = 5 * a**2 + 4
    cofactor = (25 * a**2 + 10 * a + 21) // 4
    assert q % 2 == 1 and u % 10 == 9
    assert pell_factors(q)[2] == u * cofactor
    return q, u


def parameter_class(modulus):
    """Return a class of a % 4 == 3 for which q == 1 modulo modulus."""
    assert modulus > 0
    binary = modulus & -modulus
    odd = modulus // binary
    binary = max(4, 2 * binary)
    a = odd * (-pow(5 * odd, -1, binary) % binary)
    assert 0 < a < binary * odd and a % 4 == 3
    return a, binary * odd


def main():
    assert {q for q in range(21) if (q**2 - 1) % 21 == 0} == {1, 8, 13, 20}
    for d, v in ((1, 1), (2, 4), (5, 11), (13, 29), (34, 76), (89, 199)):
        for q in range(1, 100):
            pell_factors(q, d, v)

    # Reproduce the two old transfers, then check the square-of-seven branch.
    for q in range(1, 1000, 2):
        _, _, plus, minus = pell_factors(q)
        if q % 21 in (8, 13):
            by_seven, by_three = (plus, minus) if q % 21 == 8 else (minus, plus)
            assert by_seven % 7 == by_three % 3 == 0
            split(q, 3 * (by_seven // 7))
        if q % 49 in (22, 27):
            assert (plus if q % 49 == 22 else minus) % 49 == 0
            split(q, 49)

    for period in (1, 2, 8, 9, 21, 25, 125, 1863037453200):
        modulus = HEAD_PERIOD * period
        a, step = parameter_class(modulus)
        for j in range(4):
            q, u = variable_divisor(a + j * step)
            p = 5 * q**2 - 4
            assert q % modulus == 1 and (p - 1) % (BASE * period) == 0
            assert gcd(p, u) == 1
            split(q, u)
    print("Verified Pell identities, the old transfers, and the new variable-divisor branch.")


if __name__ == "__main__":
    main()
