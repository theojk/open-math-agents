"""Certify the adaptive H2 examples using Python 3.9+ and its standard library."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod


STEP = 11_695_320
HEAD_STEP = STEP // 5

# Full prime factorizations in the order returned by quotient_specs.
QUOTIENT_FACTORS = {
    11_206_710_827_577_721: (
        (5, 41, 10933376417149),
        (1782269, 5030311733),
        (1120671082757773,),
        (10086039744819949,),
        (747114055171849,),
        (10459596772405873,),
        (71, 11311, 11628871421),
        (421, 25351681546381),
        (1867785137929621,),
        (649361, 821812361),
        (10601, 1974505039979683179270891041),
        (461, 337261, 38465376528772912313321),
    ),
    11_757_489_444_071_281: (
        (357073, 6585482209),
        (5, 5, 174821, 2152142261),
        (1175748944407129,),
        (10581740499664153,),
        (24633463, 31819831),
        (5153, 6091, 349625123),
        (9797907870059401,),
        (11197608994353601,),
        (1959581574011881,),
        (559880449717681,),
        (1195481833561, 19272362845207260601),
        (6582788477497504778386695665761,),
    ),
}

# Lucas bases and complete predecessor factorizations.
PRIME_CERTIFICATES = {
    1_782_269: (2, (2, 2, 445567)),
    6_056_119: (6, (2, 3, 3, 157, 2143)),
    8_622_973: (11, (2, 2, 3, 3, 239527)),
    20_545_309: (2, (2, 2, 3, 3, 7, 7, 19, 613)),
    22_312_501: (2, (2, 2, 3, 5, 5, 5, 5, 5, 5, 7, 17)),
    24_633_463: (5, (2, 3, 7, 19, 30869)),
    24_689_167: (19, (2, 3, 23, 178907)),
    31_819_831: (12, (2, 3, 5, 7, 151523)),
    135_145_117: (2, (2, 2, 3, 3, 47, 79873)),
    349_625_123: (2, (2, 7, 11, 41, 55373)),
    821_812_361: (3, (2, 2, 2, 5, 20545309)),
    1_257_577_933: (2, (2, 2, 3, 13, 79, 102043)),
    2_152_142_261: (2, (2, 2, 5, 43, 197, 12703)),
    5_030_311_733: (2, (2, 2, 1257577933)),
    6_585_482_209: (7, (2, 2, 2, 2, 2, 3, 277, 247649)),
    11_628_871_421: (2, (2, 2, 5, 17, 307, 111409)),
    18_869_388_191: (11, (2, 5, 7013, 269063)),
    60_361_146_539: (2, (2, 7, 11, 433, 905209)),
    1_195_481_833_561: (13, (2, 2, 2, 3, 3, 5, 7, 7, 233, 239, 1217)),
    10_933_376_417_149: (2, (2, 2, 3, 17, 67, 7757, 103123)),
    20_348_745_744_601: (23, (2, 2, 2, 3, 3, 3, 5, 5, 7, 7, 13, 17, 347981)),
    25_351_681_546_381: (6, (2, 2, 3, 5, 7, 60361146539)),
    72_835_838_417_261: (2, (2, 2, 5, 193, 18869388191)),
    559_880_449_717_681: (47, (2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 83, 6056119)),
    747_114_055_171_849: (11, (2, 2, 2, 3, 3, 7, 7, 13, 17, 53, 1097, 16481)),
    1_120_671_082_757_773: (5, (2, 2, 3, 3, 3, 7, 7, 13, 17, 53, 1097, 16481)),
    1_175_748_944_407_129: (89, (2, 2, 2, 3, 3, 3, 7, 7, 13, 17, 83, 6056119)),
    1_867_785_137_929_621: (2, (2, 2, 3, 3, 5, 7, 7, 13, 17, 53, 1097, 16481)),
    1_959_581_574_011_881: (11, (2, 2, 2, 3, 3, 5, 7, 7, 13, 17, 83, 6056119)),
    9_797_907_870_059_401: (23, (2, 2, 2, 3, 3, 5, 5, 7, 7, 13, 17, 83, 6056119)),
    10_086_039_744_819_949: (26, (2, 2, 3, 3, 3, 3, 3, 7, 7, 13, 17, 53, 1097, 16481)),
    10_459_596_772_405_873: (10, (2, 2, 2, 2, 3, 3, 7, 7, 7, 13, 17, 53, 1097, 16481)),
    10_581_740_499_664_153: (5, (2, 2, 2, 3, 3, 3, 3, 3, 7, 7, 13, 17, 83, 6056119)),
    11_197_608_994_353_601: (22, (2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 13, 17, 83, 6056119)),
    11_206_710_827_577_721: (37, (2, 2, 2, 3, 3, 3, 5, 7, 7, 13, 17, 53, 1097, 16481)),
    11_757_489_444_071_281: (29, (2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 13, 17, 83, 6056119)),
    19_272_362_845_207_260_601: (17, (2, 2, 2, 3, 3, 3, 5, 5, 7, 7, 72835838417261)),
    38_465_376_528_772_912_313_321: (3, (2, 2, 2, 5, 11, 283, 1451, 8622973, 24689167)),
    1_974_505_039_979_683_179_270_891_041: (3, (2, 2, 2, 2, 2, 5, 53, 547, 5197, 5231, 115861, 135145117)),
    6_582_788_477_497_504_778_386_695_665_761: (19, (2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 83, 2213, 119057, 6056119, 22312501)),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime_verifier(certificates):
    @lru_cache(maxsize=None)
    def verify(q):
        require(q > 1, f"Invalid prime {q}")
        if q <= 1_000_000:
            require(all(q % d for d in range(2, isqrt(q) + 1)), f"Composite {q}")
            return
        base, factors = certificates[q]
        require(prod(factors) == q - 1, f"Incomplete predecessor for {q}")
        for r in set(factors):
            verify(r)
        require(pow(base, q - 1, q) == 1, f"Bad Lucas base for {q}")
        require(all(gcd(pow(base, (q - 1) // r, q) - 1, q) == 1 for r in set(factors)),
                f"Bad Lucas order for {q}")

    return verify


verify_prime = prime_verifier(PRIME_CERTIFICATES)


def verify_factorization(value, factors):
    require(prod(factors) == value, f"Incorrect factorization of {value}")
    for q in factors:
        verify_prime(q)


def quotient_specs(p):
    return (
        (p + 4, 5, 4), (4 * p + 1, 5, 4),
        (p + 9, 10, 9), (9 * p + 1, 10, 9),
        (p + 14, 15, 7), (14 * p + 1, 15, 7),
        (5 * p + 1, 6, 5), (20 * p + 1, 21, 5),
        (p + 5, 6, 5), (p + 20, 21, 5),
        (p * p + 5, 6, 5), (p * p + 20, 21, 5),
    )


def check_neutral(p, rows):
    require(p > 18001 and (p - 1) % STEP == 0, f"Invalid progression prime {p}")
    verify_prime(p)
    specs = quotient_specs(p)
    require(len(rows) == len(specs) and len(rows[0]) >= 2, "Incomplete H2 data")
    for (numerator, denominator, modulus), factors in zip(specs, rows):
        value, remainder = divmod(numerator, denominator)
        require(remainder == 0, "Nonintegral quotient")
        verify_factorization(value, factors)
        require(all(q % modulus == 1 for q in factors), "Quotient is nonneutral")
    return len(specs)


def divisors(factors, power=1):
    result = [1]
    for q, exponent in Counter(factors).items():
        result = [d * q**i for d in result for i in range(power * exponent + 1)]
    return result


def prime_sieve(limit):
    mask = bytearray(b"\1") * (limit + 1)
    mask[:2] = b"\0\0"
    for q in range(2, isqrt(limit) + 1):
        if mask[q]:
            start = q * q
            mask[start::q] = bytes(len(range(start, limit + 1, q)))
    return (q for q in range(2, limit + 1) if mask[q])


def factor_interval(first, last):
    """Exactly factor a short interval by division through sqrt(last)."""
    remaining = list(range(first, last + 1))
    rows = [[] for _ in remaining]
    for q in prime_sieve(isqrt(last)):
        for i in range(-first % q, len(remaining), q):
            while remaining[i] % q == 0:
                rows[i].append(q)
                remaining[i] //= q
    for value, row, tail in zip(range(first, last + 1), rows, remaining):
        if tail > 1:
            row.append(tail)
        require(prod(row) == value, f"Incomplete interval factorization of {value}")
        yield row


def check_inherited_pair_exhaustion(m, head_factors):
    """Exhaust the reduced Type II pair (a,s) for proper 1<a<m dividing m."""
    shifts = candidates = 0
    for a in divisors(head_factors):
        if a in (1, m):
            continue
        b = m // a
        last_t = (a + b - 4) // (5 * a - 1)
        if last_t < 1:
            continue
        for t, factors in enumerate(factor_interval(b + 1, b + last_t), 1):
            gap = 5 * a * t + 4
            shifts += 1
            for s in divisors(factors):
                candidates += 1
                require(gcd(a, s) > 1 or (a + s) % gap != 0,
                        f"Found inherited reduced pair at {(a, t, s)}")
    return shifts, candidates


def check_divisor_shifts(p, m, head_factors):
    """Test both complete fixed-denominator targets when the shift divides m."""
    factors_at = {
        1: (2, 1_175_748_944_407_129),
        357_073: (2, 5, 31, 787, 26993, 357073),
        6_585_482_209: (2, 178537, 6585482209),
        m: (2, *head_factors),
    }
    shifts = divisors(head_factors)
    require(set(shifts) == set(factors_at), "Incomplete divisor shift list")
    tested = 0
    for u, factors in factors_at.items():
        x, gap = m + u, 5 * u + 4
        verify_factorization(x, factors)
        require(gcd(gap, p * x) == 1, "Fixed-denominator equivalence is inapplicable")
        for d in divisors(factors, power=2):
            tested += 1
            require((x + d) % gap != 0 and (5 * d + 1) % gap != 0,
                    f"Found an unexpected witness at {(u, d)}")
    return len(shifts), tested


def check_fractions(p, denominators):
    require(min(denominators) > 0, "Nonpositive denominator")
    require(sum(Fraction(1, d) for d in denominators) == Fraction(5, p),
            f"Incorrect unit fractions for {p}")
    return denominators


def check_adaptive_witness(p, a, ell, s):
    m = (p + 4) // 5
    require(1 < a < m and m % a == 0 and gcd(a, s) == 1, "Invalid inherited factor")
    quotient, rem = divmod(ell * p + a, s)
    require(rem == 0 and (quotient + 1) % (5 * a * ell) == 0, "Invalid source divisor")
    gap, rem = divmod(a + s, ell)
    require(rem == 0 and gap > 4 and (gap - 4) % (5 * a) == 0, "Invalid gap")
    u = (gap - 4) // 5
    x = m + u
    w, rem = divmod(x, a * s)
    require(rem == 0 and w > 0 and m % u != 0, "Invalid adaptive pivot")
    return u, check_fractions(p, (x, p * w * a * ell, p * w * s * ell))


def main():
    quotient_count = sum(check_neutral(p, rows) for p, rows in QUOTIENT_FACTORS.items())
    print(f"{len(QUOTIENT_FACTORS)} certified twelve-neutral primes, {quotient_count} quotients.")
    p = 11_206_710_827_577_721
    shift, triple = check_adaptive_witness(p, a=5, ell=3, s=26_032)
    print(f"Adaptive witness for {p} at u={shift}: {triple}")

    p = 11_757_489_444_071_281
    m = (p + 4) // 5
    require((p + 4) % 25 == 10, "Unexpected residue modulo 25")
    head = QUOTIENT_FACTORS[p][0]
    shifts, candidates = check_divisor_shifts(p, m, head)
    print(f"{shifts} divisor shifts and {candidates} square divisors rejected by both targets.")
    shifts, candidates = check_inherited_pair_exhaustion(m, head)
    print(f"{shifts} shifts and {candidates} reduced-pair candidates rejected.")

    x, gap, d = m + 3, 19, 2
    require(x % d == 0 and x * x % d == 0, "Invalid independent divisor")
    require((x + d) % gap == 0 and (x + x * x // d) % gap == 0, "Missing target")
    triple = check_fractions(p, (x, p * (x + d) // gap, p * (x + x * x // d) // gap))
    print(f"Independent witness for {p} at u=3: {triple}")

    p, a, s = 20_348_745_744_601, 97, 1847
    b, remainder = divmod(p + 4, 5 * a)
    require(remainder == 0 and (p - 1) % STEP == 0 and (p + 4) % 25 != 0,
            "Invalid H2 family instance")
    verify_prime(p)
    verify_prime(a)
    verify_factorization(b, (29, 6073, 238229))
    require(b == 202437**2 + 16 * 7808**2 and gcd(202437, 7808) == 1,
            "Invalid primitive quadratic representation")
    require(a % 8 == 1 and gcd(s, 5 * a * HEAD_STEP * (a - 4)) == 1, "Invalid family factor")
    shift, triple = check_adaptive_witness(p, a=a, ell=1, s=s)
    require(shift == 4 * a and all(q % 4 == 1 for q in (a, 29, 6073, 238229)),
            "Unexpected H2 family factors")
    print(f"H2 family witness for {p} at u={shift}: {triple}")
    print(f"{verify_prime.cache_info().currsize} distinct primes certified, 3 fractions checked.")


if __name__ == "__main__":
    main()
