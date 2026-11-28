"""Count the nonidentity factor residues that a fixed offset can miss.

For k = 5L-1 and p = 1 mod 5L, either normal-form numerator is 5LQ:
Q = (p+k)/(5L) or Q = (kp+1)/(5L). If Q=d*e and i*j divides L,
we may choose r,s by multiplying i,j by (d,1), (e,1), or (d,e),
in either order. Whenever k divides r+s, this gives a decomposition.

After this first filter, the search assigns each occurrence of a prime
factor of Q independently to r, to s, or to neither. This is exact for
all pairs with r*s dividing LQ when Q is coprime to k. It counts factors
with multiplicity and ignores factors equal to 1 modulo k.
"""

from argparse import ArgumentParser
from math import gcd


def weight_pairs(k):
    L = (k + 1) // 5
    divisors = [i for i in range(1, L + 1) if L % i == 0]
    return [(i, j) for i in divisors for j in divisors if L % (i*j) == 0]


def allowed_residues(k, total):
    """Residues of d that give no placement using d and Q/d."""
    if k < 4 or k % 5 != 4 or gcd(total, k) != 1:
        raise ValueError("Use k = 5L-1 and a total coprime to k")
    weights = weight_pairs(k)
    allowed = set()
    for d in range(1, k):
        if gcd(d, k) != 1:
            continue
        e = total * pow(d, -1, k) % k
        # Both weight orders occur in weights.
        pairs = ((d, 1), (e, 1), (d, e))
        if all((i*a + j*b) % k for i, j in weights for a, b in pairs):
            allowed.add(d)
    return allowed


def subgroup_survives(k, allowed, factors):
    for g in factors:
        x = g
        while x in allowed:
            x = x*g % k
            if x == 1:
                return True
    return False


def maximum_factors(k, total):
    """Return -1 for a forced placement, None for an unbounded residue count."""
    allowed = allowed_residues(k, total)
    total %= k
    if 1 not in allowed:
        return -1
    factors = allowed - {1}
    # If H is allowed, so is total*H by complementarity. Repeating a
    # generator for whole periods and appending total gives ratios in H,
    # total*H, or their inverses. None of them hits a negative weight ratio.
    if subgroup_survives(k, allowed, factors):
        return None

    weight_ratios = frozenset(i * pow(j, -1, k) % k for i, j in weight_pairs(k))
    inverses = {g: pow(g, -1, k) for g in factors}
    states = {(frozenset({1}), weight_ratios, 1)}
    maximum = -1
    length = 0
    while states:
        if any(product == total for _, _, product in states):
            maximum = length
        following = set()
        for subset_products, ratios, product in states:
            for g in factors:
                new = {g*x % k for x in subset_products}
                if new <= allowed:
                    # Equality with the old set would put the subgroup of g
                    # in subset_products, so the union grows at every step.
                    updated = ratios | {x*g % k for x in ratios} | {
                        x*inverses[g] % k for x in ratios}
                    if k - 1 not in updated:
                        following.add((subset_products | new, updated, product*g % k))
        states = following
        length += 1
    return maximum


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("offset", type=int, nargs="?", default=29)
    args = parser.parse_args()
    k = args.offset
    if k < 4 or k % 5 != 4:
        parser.error("the offset must be positive and equal to 4 modulo 5")
    for total in range(1, k):
        if gcd(k, total) == 1:
            limit = maximum_factors(k, total)
            if limit is None:
                result = "unbounded"
            elif limit == -1:
                result = "always yields a witness"
            else:
                result = str(limit)
            print(f"Q = {total:>2} mod {k}: {result}")
