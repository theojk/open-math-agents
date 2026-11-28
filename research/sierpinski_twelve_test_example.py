"""An H2 prime surviving six quotient tests and both shapes for k = 4, 9, 14.

Run with Python 3.8 or newer. All factorizations and the final unit fractions
are checked with integer arithmetic, without a factorization package.
"""

from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod


P = 235251638891369101

# Numerator, denominator, required prime residue modulus, factorization.
QUOTIENTS = (
    (P + 4, 5, 4, (61, 615389, 1253380949)),
    (4 * P + 1, 5, 4, (188201311113095281,)),
    (P + 9, 10, 9, (23525163889136911,)),
    (9 * P + 1, 10, 9, (199, 1063952135689609)),
    (P + 14, 15, 7, (15683442592757941,)),
    (14 * P + 1, 15, 7, (219568196298611161,)),
    (5 * P + 1, 6, 5, (226451, 865719437801)),
    (20 * P + 1, 21, 5, (224049179896542001,)),
    (P + 5, 6, 5, (2419601, 16204575251)),
    (P + 20, 21, 5, (11202458994827101,)),
    (P**2 + 5, 6, 5, (542899541, 16990047397208098130814761)),
    (P**2 + 20, 21, 5, (518761, 5080175337287179676576795041)),
)


def lucas_order_witness(n, factors, a):
    """Test for order n-1, given the complete prime factors of n-1."""
    return pow(a, n - 1, n) == 1 and all(
        gcd(pow(a, (n - 1) // q, n) - 1, n) == 1 for q in set(factors)
    )


@lru_cache(maxsize=None)
def certified_prime(n):
    if n < 2:
        return False
    if n <= 2_000_000:
        return all(n % d for d in range(2, isqrt(n) + 1))

    # For this example, n-1 has at most one large prime factor counting
    # multiplicity. Recursively certify the remaining cofactor as well.
    remaining = n - 1
    factors = []
    for d in range(2, min(100_000, isqrt(remaining)) + 1):
        if d * d > remaining:
            break
        while remaining % d == 0:
            remaining //= d
            factors.append(d)
    if remaining > 1:
        factors.append(remaining)
    if prod(factors) != n - 1 or not all(certified_prime(q) for q in factors):
        return False

    # Lucas's test certifies an element of order n-1 modulo n.
    return any(lucas_order_witness(n, factors, a) for a in range(2, 1000))


def verify():
    if not (P > 18001 and P % 278460 == 1 and certified_prime(P)):
        raise ValueError("The residual prime check failed")
    for numerator, denominator, modulus, factors in QUOTIENTS:
        if denominator * prod(factors) != numerator:
            raise ValueError(f"Incorrect factorization for {numerator}/{denominator}")
        if not all(q % modulus == 1 and certified_prime(q) for q in factors):
            raise ValueError(f"Prime-factor check failed for {numerator}/{denominator}")
    if len(QUOTIENTS[0][3]) < 2:
        raise ValueError("H2 requires a composite first cofactor")

    # The fixed-r Type II criterion succeeds at r=3 with multiplier w=1.
    r, f = 3, 28117109
    k, rem_k = divmod(P + 5 * r**2, f)
    h, rem_h = divmod(f + 1, 5 * r)
    s = k * h - r
    if rem_k or rem_h or s <= 0 or 5 * r * s != P + k:
        raise ValueError("Invalid Type II witness")
    denominators = (r * s, P * h * r, P * h * s)
    if sum(Fraction(1, d) for d in denominators) != Fraction(5, P):
        raise ValueError("Incorrect unit-fraction decomposition")
    return denominators


if __name__ == "__main__":
    denominators = verify()
    print(f"H2 prime {P} passes all twelve residue restrictions.")
    print(f"5/{P} = " + " + ".join(f"1/{d}" for d in denominators))
