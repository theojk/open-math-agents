"""Count H2 inputs covered by the two Lean criteria and check each witness.

Run with Python 3: python research/sierpinski_h2_scan.py
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction


def prime_factors(n):
    factors = []
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            factors.append(divisor)
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        factors.append(n)
    return factors


def product_witness(p):
    m, residual = divmod(5 * p + 1, 6)
    assert residual == 0
    for q in prime_factors(m):
        multiplier = {2: 2, 3: 3, 4: 1}.get(q % 5)
        if multiplier is None:
            continue
        d = multiplier * q
        e, remainder = divmod(5 * p + 1, d)
        assert remainder == 0 and d % 5 == e % 5 == 4
        u, v = (d + 1) // 5, (e + 1) // 5
        return u * v, p * u, p * v
    return None


def shifted_witness(p):
    x = (p + 9) // 5
    b = p * x
    # p is prime. Double each exponent to enumerate all divisors of b squared.
    divisors = [1]
    for q, exponent in Counter([p, *prime_factors(x)]).items():
        divisors = [d * q**j for d in divisors for j in range(2 * exponent + 1)]
    for d in divisors:
        if d % 9 == 7:
            e = b**2 // d
            assert (b + d) % 9 == (b + e) % 9 == 0
            return x, (b + d) // 9, (b + e) // 9
    return None


def passes_h2(p):
    if prime_factors(p) != [p]:
        return False
    factors = prime_factors((p + 4) // 5)
    return len(factors) > 1 and all(q % 4 != 3 for q in factors)


def verify(p, witness):
    assert all(d > 0 for d in witness)
    assert sum(Fraction(1, d) for d in witness) == Fraction(5, p)


def scan(limit):
    total = product = shifted = covered = 0
    first_remaining = None
    for p in range(18_181, limit + 1, 180):
        if not passes_h2(p):
            continue
        total += 1
        a, b = product_witness(p), shifted_witness(p)
        if a is not None:
            verify(p, a)
            product += 1
        if b is not None:
            verify(p, b)
            shifted += 1
        if a is not None or b is not None:
            covered += 1
        elif first_remaining is None:
            first_remaining = p
    print(f"H2 primes through {limit}: {total}")
    print(f"Product criterion: {product}; shifted criterion: {shifted}")
    print(f"Covered by either: {covered}; outside both: {total - covered}")
    print(f"First outside both: {first_remaining}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1_000_000)
    verify(19_801, (3_990, 693_035, 2_257_314))
    # The first input outside both criteria also has a decomposition.
    verify(22_861, (4_576, 9_510_176, 13_076_492))
    scan(parser.parse_args().limit)
