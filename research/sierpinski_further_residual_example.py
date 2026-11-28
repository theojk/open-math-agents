"""An H2 prime satisfying TwelveQuotientsNeutral and FurtherResidual.

Verify the prime certificates, all quotient conditions, and a Type II witness
at offset 34 with Python 3.8+ and the standard library.
"""

from fractions import Fraction
from math import prod

from sierpinski_twelve_test_example import certified_prime, lucas_order_witness


P = 402349005103501
QUOTIENTS = (
    (P + 4, 5, 4, (97, 829585577533)),
    (4 * P + 1, 5, 4, (101, 3186922812701)),
    (P + 9, 10, 9, (37, 1087429743523)),
    (9 * P + 1, 10, 9, (362114104593151,)),
    (P + 14, 15, 7, (26823267006901,)),
    (14 * P + 1, 15, 7, (375525738096601,)),
    (5 * P + 1, 6, 5, (821, 408393224831)),
    (20 * P + 1, 21, 5, (383189528670001,)),
    (P + 5, 6, 5, (4261, 15737659591)),
    (P + 20, 21, 5, (19159476433501,)),
    (P**2 + 5, 6, 5, (12381282863321, 2179159242420581)),
    (P**2 + 20, 21, 5, (7708796281322717797320117001,)),
)

# For these two primes the trial division in certified_prime needs help.
# Each entry gives a Lucas witness and the complete factorization of n-1.
PREDECESSORS = {
    2179159242420581: (2, (2, 2, 5, 7, 7, 621937, 3575333)),
    7708796281322717797320117001: (
        22, (2, 2, 2, 3, 5, 5, 5, 13, 17, 19, 23, 139, 197, 3469, 132257, 2117813),
    ),
}


def verify_prime(n):
    if n in PREDECESSORS:
        a, factors = PREDECESSORS[n]
        return (prod(factors) == n - 1 and all(certified_prime(q) for q in factors)
                and lucas_order_witness(n, factors, a))
    return certified_prime(n)


def verify():
    if P <= 18001 or P % 278460 != 1 or not verify_prime(P):
        raise ValueError("Invalid residual prime")
    for numerator, denominator, modulus, factors in QUOTIENTS:
        if denominator * prod(factors) != numerator:
            raise ValueError(f"Incorrect factorization for {numerator}/{denominator}")
        if not all(verify_prime(q) and q % modulus == 1 for q in factors):
            raise ValueError(f"Prime or residue check failed for {numerator}/{denominator}")
    if len(QUOTIENTS[0][3]) < 2:
        raise ValueError("H2 requires the first cofactor to be composite")

    # With two distinct prime factors these four products exhaust the divisors.
    q, t = 47, 8275263225533
    if 30 * q * t != 29 * P + 1 or not all(verify_prime(x) for x in (q, t)):
        raise ValueError("Incorrect offset-29 factorization")
    if {d % 29 for d in (1, q, t, q * t)} != {1, 18, 21}:
        raise ValueError("Unexpected offset-29 divisor residues")
    if (P + 29) % 430 == 0 or ((P + 4) % 25 == 0 and P % 20884500 != 3341521):
        raise ValueError("Additional residual congruences failed")

    # 373 is -1 modulo 34, so r=1 and s=373 give h=(r+s)/34=11.
    k, s = 34, 373
    w, rem_w = divmod(P + k, 5 * s)
    h, rem_h = divmod(s + 1, k)
    if rem_w or rem_h or min(w, h) <= 0:
        raise ValueError("Invalid offset-34 witness")
    denominators = (w * s, P * w * h, P * w * h * s)
    if sum(Fraction(1, d) for d in denominators) != Fraction(5, P):
        raise ValueError("Incorrect unit-fraction decomposition")
    return denominators


if __name__ == "__main__":
    denominators = verify()
    print(f"H2 prime {P} satisfies the twelve quotient and further residual conditions.")
    print(f"5/{P} = " + " + ".join(f"1/{d}" for d in denominators))
