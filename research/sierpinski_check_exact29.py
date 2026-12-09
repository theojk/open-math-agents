"""Check the fixed offset 29 classification and its arithmetic certificates.

Run with Python 3.8+ and the standard library. With --p P, also test both
branches for P using exact trial division (which can be slow for large P).
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod

OFFSET = 29
ORDER = OFFSET - 1
LOG = {pow(2, j, OFFSET): j for j in range(ORDER)}
TARGET = ORDER // 2
ALPHABET = (1, 2, 3, 4, 5, 6, 7, 11, 12)
CAPS = (7, 3, 2, 1, 1, 2, 1, 5, 2)
MAXIMAL_LARGE = (
    (1, 6), (2, 5), (4, 7), (5, 7), (5, 12), (11, 12), (12, 12),
    (1, 1, 5), (5, 6, 6), (5, 11, 11), (6, 6, 11),
    (6, 11, 11, 11), (11, 11, 11, 11, 11),
)
OLD_ALLOWED = {1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25}
OLD_LOGS = {LOG[r] for r in OLD_ALLOWED}
OLD_EXTRA = {(1, 11, 12), (3, 3, 6), (6, 6, 12), (3,) * 4, (6,) * 4}

P = 402349005103501
QI_FACTORS = (47, 8275263225533)
QII_FACTORS = (31, 127, 181, 499, 37717)
# Numerator, denominator, neutrality modulus, and complete prime factorization.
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
PREDECESSORS = {
    2179159242420581: (2, (2, 2, 5, 7, 7, 621937, 3575333)),
    7708796281322717797320117001: (
        22, (2, 2, 2, 3, 5, 5, 5, 13, 17, 19, 23, 139, 197, 3469, 132257, 2117813),
    ),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def extend(sums, a, coefficients):
    return {(s + c * a) % ORDER for s in sums for c in coefficients}


def sumset(logs, coefficients):
    sums = {0}
    for a in logs:
        sums = extend(sums, a, coefficients)
    return sums


def folded(logs):
    return tuple(sorted(min(j, ORDER - j) for j in logs if j))


def classified_failure(bag):
    if bag and not set(bag) <= set(ALPHABET):
        return False
    if sum(bag) <= 7 and all(a <= 4 for a in bag):
        return True
    counts = Counter(bag)
    return any(all(k <= template.count(a) for a, k in counts.items())
               for template in MAXIMAL_LARGE)


def survivors(alphabet, coefficients, allowed):
    """Enumerate hereditary survivors in order of length, preserving repetitions."""
    frontier = {(): {0}}
    while frontier:
        yield frontier
        following = {}
        for bag, sums in frontier.items():
            for a in alphabet:
                if not bag or a >= bag[-1]:
                    updated = extend(sums, a, coefficients)
                    if updated <= allowed:
                        following[bag + (a,)] = updated
        frontier = following


def verify_classification():
    require(len(LOG) == ORDER and LOG[3] == 5 and LOG[28] == TARGET,
            "Incorrect primitive root or mandatory logs")
    signed = (-1, 0, 1)
    mandatory = sumset((LOG[2], LOG[3]), signed)
    forbidden = {(TARGET - a) % ORDER for a in mandatory}
    allowed = set(range(ORDER)) - forbidden
    require(forbidden == {8, 9, 10, 13, 14, 15, 18, 19, 20},
            "Incorrect forbidden sums")
    caps = tuple(next(m for m in range(1, ORDER) if m * a % ORDER in forbidden) - 1
                 for a in range(1, TARGET + 1))
    require(tuple(a for a in range(1, TARGET + 1) if caps[a - 1]) == ALPHABET
            and tuple(caps[a - 1] for a in ALPHABET) == CAPS, "Incorrect multiplicity caps")

    levels = list(survivors(ALPHABET, signed, allowed))
    require(tuple(map(len, levels)) == (1, 9, 22, 16, 9, 5, 2, 1),
            "Incorrect exact frontier counts")
    all_bags = {bag: sums for level in levels for bag, sums in level.items()}
    maximal_large = {bag for bag, sums in all_bags.items() if bag and bag[-1] >= 5
                     and not any(extend(sums, a, signed) <= allowed for a in ALPHABET)}
    require(maximal_large == set(MAXIMAL_LARGE), "Incorrect maximal multisets")
    for multiplicities in product(*(range(cap + 1) for cap in CAPS)):
        bag = tuple(a for a, k in zip(ALPHABET, multiplicities) for _ in range(k))
        require(classified_failure(bag) == (bag in all_bags), f"Incorrect classification for {bag}")

    type_i = {bag for bag in all_bags if 0 in sumset(bag, (-1, 1))}
    require(tuple(sum(len(bag) == i for bag in type_i) for i in range(8))
            == (1, 0, 6, 3, 4, 1, 1, 0), "Incorrect Type I frontier counts")
    require(set(levels[7]) == {(1,) * 7} and {b for b in type_i if len(b) == 6} == {(1,) * 6},
            "Incorrect extremal bags")
    old_levels = list(survivors(sorted(OLD_LOGS - {0}), (0, 1), OLD_LOGS))
    require(tuple(map(len, old_levels)) == (1, 12, 34, 28, 13, 4, 1),
            "Incorrect old subset-sum frontier counts")
    old_type_i = {folded(bag) for level in old_levels for bag in level if sum(bag) % ORDER == 0}
    require(old_type_i == type_i | OLD_EXTRA and not type_i & OLD_EXTRA,
            "Incorrect difference from the old Type I test")


def trial_factors(n, limit):
    factors = []
    for d in range(2, min(limit, isqrt(n)) + 1):
        if d * d > n:
            break
        while n % d == 0:
            factors.append(d)
            n //= d
    if n > 1:
        factors.append(n)
    return tuple(factors)


@lru_cache(maxsize=None)
def certified_prime(n):
    if n < 2:
        return False
    if n <= 2_000_000:
        return trial_factors(n, isqrt(n)) == (n,)
    if n in PREDECESSORS:
        a, factors = PREDECESSORS[n]
        bases = (a,)
    else:
        factors = trial_factors(n - 1, 100_000)
        bases = range(2, 1000)
    # A unit of order n-1 modulo n proves primality.
    return (prod(factors) == n - 1 and all(certified_prime(q) for q in factors)
            and any(pow(a, n - 1, n) == 1
                    and all(gcd(pow(a, (n - 1) // q, n) - 1, n) == 1 for q in set(factors))
                    for a in bases))


def quotient(p, branch):
    return (29 * p + 1 if branch == "I" else p + 29) // 30


def witness(factors):
    """Find r,s by storing a representative pair for each ratio log."""
    if factors.count(OFFSET) >= 2:
        return OFFSET, OFFSET
    pairs = {0: (1, 1)}
    for q in (2, 3) + tuple(factors):
        if q == OFFSET:
            continue
        j = LOG[q % OFFSET]
        updated = pairs.copy()
        for a, (r, s) in pairs.items():
            updated[(a + j) % ORDER] = (q * r, s)
            updated[(a - j) % ORDER] = (r, q * s)
        pairs = updated
    return pairs.get(TARGET)


def denominators(p, branch, pair):
    r, s = pair
    n = 6 * quotient(p, branch)
    w, rem_w = divmod(n, r * s)
    h, rem_h = divmod(r + s, OFFSET)
    require(min(w, h, r, s) > 0 and not (rem_w or rem_h), "Invalid normal-form pair")
    result = (p * n, w * h * r, w * h * s) if branch == "I" else (n, p * w * h * r, p * w * h * s)
    require(sum(Fraction(1, d) for d in result) == Fraction(5, p), "Incorrect unit fractions")
    return result


def checked_factors(p, branch, factors):
    require(prod(factors) == quotient(p, branch) and all(map(certified_prime, factors)),
            f"Incorrect factorization for {p}, Type {branch}")


def verify_examples():
    for p, branch, factors, length in (
        (10367611, "I", (2, 2, 2, 73, 131, 131), 6),
        (922531, "II", (2, 2, 2, 2, 2, 31, 31), 7),
    ):
        checked_factors(p, branch, factors)
        require(p % 30 == 1 and certified_prime(p) and witness(factors) is None
                and folded(LOG[q % OFFSET] for q in factors) == (1,) * length,
                f"Incorrect sharp example for Type {branch}")

    # Three cases for a nonunit Type II budget: one 29 with no witness,
    # one 29 with a unit witness, and two 29s with a nonunit witness.
    for factors, succeeds in (((29,), False), ((29, 43), True), ((29, 29), True)):
        p = 30 * prod(factors) - 29
        pair = witness(factors)
        require((pair is not None) == succeeds, f"Incorrect nonunit result for {p}")
        if pair is not None:
            denominators(p, "II", pair)

    require(P > 18001 and P % 278460 == 1 and P % 180 == 1 and certified_prime(P),
            "Incorrect original H2 prime")
    for numerator, denominator, modulus, factors in QUOTIENTS:
        require(denominator * prod(factors) == numerator
                and all(q % modulus == 1 and certified_prime(q) for q in factors),
                f"Incorrect twelve-neutral certificate for {numerator}/{denominator}")
    require(len(QUOTIENTS[0][3]) > 1, "H2 requires a composite first cofactor")
    checked_factors(P, "I", QI_FACTORS)
    checked_factors(P, "II", QII_FACTORS)
    old_residues = {pow(2, j, OFFSET) for j in sumset((LOG[q % OFFSET] for q in QI_FACTORS), (0, 1))}
    require(old_residues == {1, 18, 21} and old_residues <= OLD_ALLOWED
            and (P + 29) % 430 != 0 and (P + 4) % 25 != 0, "FurtherResidual failed")
    require(witness(QI_FACTORS) is None and witness(QII_FACTORS) is not None,
            "Example should succeed only in Type II at offset 29")
    result = denominators(P, "II", (181, 254))
    print(f"Original H2 prime {P} passes TwelveQuotientsNeutral and FurtherResidual.")
    print(f"Type II at k=29, r=181, s=254: 5/{P} = " + " + ".join(f"1/{d}" for d in result))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--p", type=int, help="test an additional positive p congruent to 1 mod 30")
    args = parser.parse_args()
    if args.p is not None and (args.p < 1 or args.p % 30 != 1):
        parser.error("--p must be positive and congruent to 1 mod 30")
    verify_classification()
    print("Verified 65 failure bags, 16 compatible with Type I, and sharp bounds I=6, II=7.")
    verify_examples()
    if args.p is not None:
        for branch in ("I", "II"):
            q = quotient(args.p, branch)
            if args.p == P:
                factors = QI_FACTORS if branch == "I" else QII_FACTORS
            else:
                factors = trial_factors(q, isqrt(q))
            pair = witness(factors)
            result = f"r,s={pair}, denominators={denominators(args.p, branch, pair)}" if pair else "fails"
            print(f"p={args.p}, Type {branch}, Q={q}, prime factors={factors}: {result}")


if __name__ == "__main__":
    main()
