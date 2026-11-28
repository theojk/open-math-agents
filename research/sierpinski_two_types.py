"""Search both prime-denominator parametrizations with a bounded choice of k.

Type I has one denominator divisible by p and Type II has two. The variables
below specialize Section 2 of Pomerance and Weingartner, Exceptions to the
Erdős–Straus–Schinzel conjecture: https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf

For M = (p*k+1)/5 or (p+k)/5, writing k/M = 1/u + 1/v gives
(k*u-M)*(k*v-M) = M**2. Testing a complementary divisor pair is exact for
that M. The bound on k limits the search across different M.

For p = 1 mod 180, the short tests also have exact prime-factor criteria.
In the normal form, we need r*s dividing M and k dividing r+s. For k=4,
M is odd in either type. A prime q = 3 mod 4 dividing M gives (r,s)=(1,q).
If every prime factor is 1 mod 4, every divisor is 1 mod 4, so no pair works.

For k=9, write M=2m, where m = 1 mod 9 in either type. If every prime of m
is 1 mod 9, the divisors of M are 1 or 2 mod 9, so no pair works. Otherwise
choose a prime q of m outside 1 mod 9 and write m=q*v. The residues of q,v
are inverses. If one is 8, pair that factor with 1. For residues 4 and 7,
double the factor of residue 4 and pair it with 1. For residues 2 and 5,
double the factor of residue 2 and pair it with the factor of residue 5.
Each pair has product dividing 2m and sum divisible by 9.
"""

from argparse import ArgumentParser
from collections import Counter

from sierpinski_h2_scan import h2_primes, prime_factors, verify


def two_terms(k, m):
    """Solve k/m = 1/u + 1/v, retaining one witness per residue pair.

    For each occurrence of q in m, the two factors of m² can receive
    (1,q²), (q,q), or (q²,1). Pairs with the same residues modulo k admit
    the same future choices. When gcd(k,m)=1 the first residue determines
    the second, so at most k states survive each step.
    """
    if m < 1:
        return None
    if 2*m % k == 0:
        return 2*m // k, 2*m // k
    pairs = {(1 % k, 1 % k): (1, 1)}
    prefix = 1
    for q in prime_factors(m):
        prefix *= q
        following = {}
        for d, e in pairs.values():
            for x, y in ((d, e*q*q), (d*q, e*q), (d*q*q, e)):
                following.setdefault((x % k, y % k), (x, y))
        target = -prefix % k
        if (target, target) in following:
            d, e = following[target, target]
            # All remaining prime factors can be split evenly between d and e.
            scale = m // prefix
            u = scale * (prefix + d) // k
            v = scale * (prefix + e) // k
            return min(u, v), max(u, v)
        pairs = following
    return None


def shape_witness(p, k, *, type_one):
    numerator = p * k + 1 if type_one else p + k
    m, remainder = divmod(numerator, 5)
    if remainder:
        return None
    pair = two_terms(k, m)
    if pair is None:
        return None
    u, v = pair
    return (p * m, u, v) if type_one else (m, p * u, p * v)


def scan(limit, max_k):
    counts = Counter()
    first_miss = None
    for p in h2_primes(limit):
        for k in range(4, max_k + 1, 5):  # Both numerators require k = 4 mod 5.
            for type_one in (True, False):
                witness = shape_witness(p, k, type_one=type_one)
                if witness is not None:
                    verify(p, witness)
                    counts[k, "I" if type_one else "II"] += 1
                    break
            else:
                continue
            break
        else:
            counts["missing"] += 1
            if first_miss is None:
                first_miss = p
    print(f"H2 primes through {limit}: {sum(counts.values())}")
    print(f"First hits by k and type (I tested first): {dict(counts)}")
    print(f"First outside k <= {max_k}: {first_miss}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1_000_000)
    parser.add_argument("--max-k", type=int, default=9)
    args = parser.parse_args()
    scan(args.limit, args.max_k)
