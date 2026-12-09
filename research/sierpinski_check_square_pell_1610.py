"""Certify Acer's class-1610 seed and fixed-norm progression using integers."""

from math import gcd, lcm, prod

from sierpinski_check_adaptive42 import divisors, prime_verifier, quotient_specs
from sierpinski_check_square_pell import BASE, pell_factors, split
from sierpinski_check_square_pell_variable import residue_tables


Q = 18448392689
P = 1701715964037743253601
H = 110
U = 243890349
NORM_FACTORS = (3, 7, 3001, 567049638194677501, 81034093516821872701)
OFFSET_QUOTIENT = 1644992098569818478481

# Lucas witnesses with complete predecessor factorizations.
CERTIFICATES = {
    3614497: (5, (2, 2, 2, 2, 2, 3, 23, 1637)),
    9922399: (3, (2, 3, 557, 2969)),
    39689597: (2, (2, 2, 9922399)),
    109302779: (2, (2, 13, 13, 323381)),
    18448392689: (6, (2, 2, 2, 2, 11, 29, 3614497)),
    27597793757: (2, (2, 2, 13, 7873, 67411)),
    75606618425957: (2, (2, 2, 476237, 39689597)),
    567049638194677501: (6, (2, 2, 3, 5, 5, 5, 5, 75606618425957)),
    81034093516821872701: (6, (2, 2, 3, 5, 5, 7, 13, 17, 23, 151, 389, 823, 157037)),
    81034093525606821601: (37, (2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 23, 29, 823, 3614497)),
    170171596403774325361: (31, (2, 2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 17, 23, 29, 823, 3614497)),
    1361372771230194602881: (37, (2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 17, 23, 29, 823, 3614497)),
    1644992098569818478481: (59, (2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 17, 23, 29, 29, 823, 3614497)),
    1701715964037743253601: (37, (2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 11, 13, 17, 23, 29, 823, 3614497)),
}
prove_prime = prime_verifier(CERTIFICATES)


def check_quotients():
    neutral = {
        1: (Q, Q),
        2: (1361372771230194602881,),
        3: (170171596403774325361,),
        10: (81034093525606821601,),
        12: NORM_FACTORS[2:],
    }
    failures = {4: 221957, 5: 109302779, 6: 157, 7: 59, 8: 27597793757, 9: 258827}
    unchecked = {11}
    assert neutral.keys().isdisjoint(failures)
    assert unchecked.isdisjoint(neutral.keys() | failures.keys())
    assert neutral.keys() | failures.keys() | unchecked == set(range(1, 13))
    for i, (numerator, denominator, modulus) in enumerate(quotient_specs(P), 1):
        value, rem = divmod(numerator, denominator)
        assert rem == 0
        if i in neutral:
            assert prod(neutral[i]) == value
            for prime in neutral[i]:
                prove_prime(prime)
                assert prime % modulus == 1
        elif i in failures:
            prime = failures[i]
            prove_prime(prime)
            assert value % prime == 0 and prime % modulus != 1
    print(f"Neutral quotients {sorted(neutral)}, failures {failures}, unchecked {sorted(unchecked)}")


def check_seed():
    prove_prime(P)
    prove_prime(Q)
    assert P == 5 * Q**2 - 4 and P > 18001 and P % BASE == 1 and Q % 4 == 1

    assert 30 * OFFSET_QUOTIENT == 29 * P + 1
    prove_prime(OFFSET_QUOTIENT)
    offset_divisors = divisors((OFFSET_QUOTIENT,))
    assert offset_divisors == [1, OFFSET_QUOTIENT]
    assert {d % 29 for d in offset_divisors} == {1}
    assert (P + 29) % 430 == 150
    assert (P + 4) % 25 == 5

    assert prod(NORM_FACTORS) == P**2 + 20
    for prime in NORM_FACTORS:
        prove_prime(prime)
    norm_divisors = divisors(NORM_FACTORS)
    assert len(norm_divisors) == len(set(norm_divisors)) == 32
    assert {d % 10 for d in norm_divisors} == {1, 3, 7} and (-P) % 10 == 9

    p, h, plus, _ = pell_factors(Q, 5, 11)
    assert (p, h) == (P, H) and plus % U == 0
    assert gcd(P, 5 * H) == 1 and (P + U) % (5 * H) == 0
    assert U * 11873521171027992954217589503389449 == P**2 + 5 * H**2
    print(f"Seed passes FurtherResidual and misses H=2. Denominators {split(Q, U, 5, 11)}")
    check_quotients()


def check_progression():
    pairs, extra, survivors = residue_tables()
    t, rem = divmod(P - 1, BASE)
    assert rem == 0 and t == 6111168440845160 and t % 24150 == 1610 in survivors
    assert all((t // d) % m != b for d, rows in pairs.items() if t % d == 0 for m, b in rows)
    assert all(t % m != b for m, b in extra)

    pair_periods = [d * m for d, rows in pairs.items() for m, _ in rows]
    extra_periods = [m for m, _ in extra]
    index_period = lcm(24150, *pair_periods, *extra_periods)
    assert index_period == 1863037453200

    scale = 5 * Q**2
    modulus = lcm(BASE * index_period, 5 * H, U, 5 * Q * scale)
    assert modulus == 264809382173995850462556648074093042336506121842695144000
    step, rem = divmod(modulus, scale)
    assert rem == 0 and modulus % (BASE * index_period) == modulus % (5 * H) == modulus % U == 0
    assert P + 4 == scale and gcd(P, modulus) == 1
    assert step % 4 == step % (5 * Q) == 0
    # The primes of the scale already divide the step, so b is a unit
    # at every prime of the full modulus.
    print(f"Class 1610 misses 872 pair and 55 additional rows. Progression modulus {modulus}")
    print(f"Cofactor is Q^2 times b = 1 + {step}*k")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_seed()
    check_progression()
