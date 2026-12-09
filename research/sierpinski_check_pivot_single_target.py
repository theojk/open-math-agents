"""Check when the second square-divisor test suffices at a fixed first denominator."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

from sierpinski_check_square_pell_variable import residue_tables


def check(condition, message):
    if not condition:
        raise ValueError(message)


def divisors(n):
    return sorted({a for d in range(1, isqrt(n) + 1) if n % d == 0 for a in (d, n // d)})


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor_divisors(factors):
    values = {1}
    for q in factors:
        values.update(d*q for d in tuple(values))
    return values


def forbidden(L):
    k = 5*L - 1
    return {-L * pow(e, -1, k) % k for e in divisors(L*L)}


def missing_pairs(L):
    k = 5*L - 1
    target = forbidden(L)
    bad = set()
    pairs = 0
    for b in range(1, k):
        if gcd(b, k) != 1:
            continue
        for ratio in target:
            a = ratio*b % k
            pairs += 1
            if all(pow(a, i, k)*pow(b, j, k) % k not in target
                   for i, j in product(range(3), repeat=2)):
                bad.add((a, b))
    return pairs, bad


def gap29_patterns():
    log = {pow(2, i, 29): i for i in range(28)}
    check(len(log) == 28, "Wrong primitive root")
    banned = {log[r] for r in forbidden(6)}
    signed = set()
    def walk(bag, residues, start):
        signed.add(bag)
        for a in range(start, 28):
            after = residues | {(r + a) % 28 for r in residues} | {(r + 2*a) % 28 for r in residues}
            if after.isdisjoint(banned):
                check(len(bag) < 27, "Enumeration did not terminate at the group bound")
                walk((*bag, a), after, a)
    walk((), {0}, 1)
    maximal = {bag for bag in signed
               if not any(tuple(sorted((*bag, a))) in signed for a in range(1, 28))}
    model = [(1,1,1,-3), (1,1,1,-2,-1), (1,1,1,-1,-1,-1), (1,2,-3),
             (1,2,-2,-1), (3,-3), (6,-6), (11,11,-11,-11), (12,-12), (6,11,11)]
    expected = {tuple(sorted(e*x % 28 for x in bag)) for e in (1, -1) for bag in model}
    check(maximal == expected, "Wrong maximal multisets")
    check(Counter(map(len, signed)) == dict(enumerate((1,12,20,18,11,4,1))), "Wrong failure counts")
    return len(signed), len(maximal)


def example(p, L, w_factors, head_factors, expected, tables=False):
    k = 5*L - 1
    W = prod(w_factors)
    M = L*W
    check(prime(p) and p % 180 == 1 and p > 18001 and p+k == 5*M, "Wrong input")
    check(all(prime(q) for q in w_factors + head_factors), "Uncertified prime factor")
    check(5*prod(head_factors) == p+4 and len(head_factors) >= 2 and
          all(q % 4 == 1 for q in head_factors), "Wrong H2 head")
    if tables:
        pairs, extra, survivors = residue_tables()
        t, rem = divmod(p-1, 278460)
        check(rem == 0 and t % 24150 in survivors and
              not any(t % d == 0 and (t//d) % m == b for d, rows in pairs.items() for m, b in rows)
              and not any(t % m == b for m, b in extra), "A historic row covers the example")
    ds = sorted(e*f for e in divisors(L*L) for f in factor_divisors(w_factors*2))
    first = [d for d in ds if (M+d) % k == 0]
    second = [e for e in ds if (5*e+1) % k == 0]
    check((bool(first), bool(second)) == expected, "Wrong two targets")
    if first:
        d = first[0]
        y, z = p*(M+d)//k, p*(M+M*M//d)//k
    else:
        e = second[0]
        y, z = (p*M+M*M//e)//k, (p*M+p*p*e)//k
    check(min(M,y,z) > 0 and Fraction(5,p) == sum(Fraction(1,d) for d in (M,y,z)), "Wrong units")
    return M, y, z


def main():
    counts = [missing_pairs(L) for L in range(1, 10)]
    check(all(not bad for _, bad in counts[:6]), "Single-target implication failed")
    check([len(bad) for _, bad in counts[6:]] == [4, 8, 8], "Wrong exceptions beyond 29")
    check(counts[5][0] == 252, "Wrong unit-pair count at 29")
    print("Gap 4, 9, 14, 19, 24, 29: both-target success is equivalent to second-target success for M=L*W.")
    print("Gap 29 oriented failure patterns and maximal patterns:", gap29_patterns())
    e29 = example(37498815901, 6, [73,17122747], [101,74255081], (False, True), True)
    e34 = example(670321, 7, [107,179], [5,26813], (True, False))
    e44 = example(84796639201, 9, [4153,453737], [3769,4499689], (True, False), True)
    print("Exact decomposition, k=29:", e29)
    print("Exact decomposition, k=34:", e34)
    print("Exact decomposition, k=44:", e44)


if __name__ == "__main__":
    main()
