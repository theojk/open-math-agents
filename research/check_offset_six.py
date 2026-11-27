"""A finite residue check for the offset a = 6 in the Sierpinski 5/p problem."""

from collections import Counter
from itertools import product
from math import gcd, prod

from sierpinski_h2_scan import passes_h2, prime_factors, verify


def shortest_certificate(factors):
    # A divisor of N = 7 mod 30 has residue 29 iff its complement has residue 23.
    lengths = {1: 0}
    for q in factors:
        for r, length in tuple(lengths.items()):
            residue = r * q % 30
            lengths[residue] = min(lengths.get(residue, length + 1), length + 1)
    return min((lengths[r] for r in (23, 29) if r in lengths), default=None)


def check_all_patterns():
    # Residue 1 can be removed. A prime of residue 23 or 29 is its own certificate.
    residues = [r for r in range(2, 30) if gcd(r, 30) == 1 and r not in (23, 29)]
    orders = [next(k for k in range(1, 9) if pow(r, k, 30) == 1) for r in residues]
    # For an element of order h a shortest product uses at most h-1 copies.
    # Any count >= h-1 can be reduced to [h-1, 2*h-2] with the same residue
    # modulo h, preserving both the total product and all shortest products.
    counts = Counter()
    for pattern in product(*(range(2 * h - 1) for h in orders)):
        factors = [r for r, count in zip(residues, pattern) for _ in range(count)]
        if prod(factors) % 30 == 7:
            length = shortest_certificate(factors)
            assert length is None or length <= 3
            counts[length] += 1
    return counts


if __name__ == "__main__":
    print("Normalized patterns, grouped by shortest certificate:", check_all_patterns())
    p = 2_571_361_021
    assert p % 180 == 1 and passes_h2(p)
    factors = prime_factors(p + 6)
    assert factors == [17] * 5 + [1811]
    assert shortest_certificate(factors) == 3
    d = 1811 * 17**2
    assert (p + 6) % d == 0 and (d + 1) % 30 == 0
    b, k = (p + 6) // d, (d + 1) // 30
    verify(p, (6 * b * k, p * b * k, 6 * p * k))
    print(f"H2 prime requiring three factors for offset six: {p}")
