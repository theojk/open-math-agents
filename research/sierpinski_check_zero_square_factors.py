"""Verify the zero-class square-factor sample using integer arithmetic."""

from math import gcd, isqrt, lcm, prod


A_FACTOR = 61
SHIFT_FACTOR = 557
COFACTOR = 11868699924362169929530681
PRIME = 220817162092758171538918320001
RECIPROCAL_QUOTIENT = 176653729674206537231134656001

# Each entry gives a Lucas witness and the complete factorization of n - 1.
CERTIFICATES = {
    137: (3, ((2, 3), (17, 1))),
    173: (2, ((2, 2), (43, 1))),
    347: (2, ((2, 1), (173, 1))),
    165173: (2, ((2, 2), (7, 1), (17, 1), (347, 1))),
    521: (3, ((2, 3), (5, 1), (13, 1))),
    541: (2, ((2, 2), (3, 3), (5, 1))),
    563723: (2, ((2, 1), (521, 1), (541, 1))),
    211319: (11, ((2, 1), (19, 1), (67, 1), (83, 1))),
    5249163961: (7, ((2, 3), (3, 3), (5, 1), (23, 1), (211319, 1))),
    36408201233497: (5, ((2, 3), (3, 1), (17, 2), (5249163961, 1))),
    COFACTOR: (31, ((2, 3), (3, 1), (5, 1), (61, 1), (79, 1), (563723, 1),
                    (36408201233497, 1))),
    PRIME: (94, ((2, 7), (3, 5), (5, 4), (7, 2), (11, 2), (13, 1), (17, 1),
                 (19, 2), (23, 1), (29, 1), (37, 1), (43, 1), (137, 1), (165173, 1))),
    RECIPROCAL_QUOTIENT: (41, ((2, 9), (3, 5), (5, 3), (7, 2), (11, 2), (13, 1),
                               (17, 1), (19, 2), (23, 1), (29, 1), (37, 1), (43, 1),
                               (137, 1), (165173, 1))),
}


def prove_prime(n):
    assert n >= 2
    if n <= 1000:
        assert all(n % d for d in range(2, isqrt(n) + 1)), n
        return
    witness, factors = CERTIFICATES[n]
    assert prod(q**e for q, e in factors) == n - 1
    assert pow(witness, n - 1, n) == 1
    for q, _ in factors:
        prove_prime(q)
        assert gcd(pow(witness, (n - 1) // q, n) - 1, n) == 1


def main():
    a, s, b, p, reciprocal = A_FACTOR, SHIFT_FACTOR, COFACTOR, PRIME, RECIPROCAL_QUOTIENT
    for prime in (a, s, b, p, reciprocal):
        prove_prime(prime)

    index_modulus = 51233529963000
    modulus_factors = (2**3, 3, 5**3, 7, 11**2, 19, 23, 29, 37, 43)
    assert prod(modulus_factors) == index_modulus
    base = 767032203901151265877800001
    step = 1803689589252926395680660000
    head_modulus = 55692 * index_modulus
    assert gcd(a * s, head_modulus) == gcd(a, s) == 1
    assert step == lcm(5 * head_modulus, 5 * a**3, s) == 5 * a**3 * s * head_modulus
    assert 0 < base < step and p == base + 122 * step
    assert base % (5 * head_modulus) == 1
    assert (base + 4) % (5 * a**3) == 5 * a**2
    assert base % s == (-(5 * a + 4)) % s

    index, remainder = divmod(p - 1, 278460)
    assert remainder == 0 and index == index_modulus * 15478031484
    for period in (345, 50352363600, 186303745320):
        assert index % period == 0
    head = a * a * b
    assert p > 18001 and p + 4 == 5 * head
    assert b % a == 1 and a % 4 == b % 4 == reciprocal % 4 == 1
    assert 5 * reciprocal == 4 * p + 1

    assert s == 9 * a + 8
    w, remainder = divmod(a * b + 1, s)
    assert remainder == 0 and w == 1299803761913989884562606
    x, y, z = a * s * w, 2 * p * w * a, 2 * p * w * s
    assert (x, y, z) == (44163432418551634307783664062,
                         35016315313967279275885321651944857496923653127630877932,
                         319739141473438927158493838690709600422729094952301623084)
    assert 0 < x < p and gcd(a, s) == 1
    assert 2 * (5 * x - p) == a + s
    assert 5 * x * y * z == p * (x * y + x * z + y * z)
    assert (a * b + 1) % (4 * a + 4) != 0

    # The sample has a witness for the earlier offset-nine test.
    divisor = 18089 * 22133
    assert (p + 9) == 5 * (head + 1)
    assert divisor % 9 == 7 and (head + 1) % divisor == 0
    print(f"Certified p={p}, b={b}, B={reciprocal}, and index t={index}")


if __name__ == "__main__":
    main()
