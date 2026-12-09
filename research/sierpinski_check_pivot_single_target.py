"""Check when the second square-divisor test suffices at a fixed first denominator."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

from sierpinski_check_exact29 import denominators, witness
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


def check_input(p, head_factors, tables):
    check(prime(p) and p % 180 == 1 and p > 18001, "Wrong H2 input")
    check(5*prod(head_factors) == p+4 and len(head_factors) >= 2 and
          all(prime(q) and q % 4 == 1 for q in head_factors), "Wrong H2 head")
    if tables:
        pairs, extra, survivors = residue_tables()
        t, rem = divmod(p-1, 278460)
        check(rem == 0 and t % 24150 in survivors and
              not any(t % d == 0 and (t//d) % m == b for d, rows in pairs.items() for m, b in rows)
              and not any(t % m == b for m, b in extra), "A historic row covers the example")


def example(p, L, w_factors, head_factors, expected, tables=False):
    k = 5*L - 1
    M = L*prod(w_factors)
    check_input(p, head_factors, tables)
    check(p+k == 5*M and all(prime(q) for q in w_factors), "Wrong first denominator")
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


def check_joint_examples():
    # Each triple records the head, W=(p+29)/30, and Q=(29p+1)/30 by prime factors.
    inputs = [
        (37498815901, [101, 74255081], [73, 17122747], [36248855371], (False, True)),
        (19597179421, [5, 783887177], [5, 130647863], [151, 487, 257611], (True, False)),
        (170591557501, [6761, 5046341], [131, 43407521], [164905172251], (False, False)),
    ]
    for p, head, wf, qf, expected in inputs:
        check_input(p, head, True)
        check(all(prime(v) for v in wf+qf) and 30*prod(wf) == p+29 and
              30*prod(qf) == 29*p+1, "Incorrect quotient factorization")
        M, n = 6*prod(wf), 6*prod(qf)
        d1 = factor_divisors(([2,3]+qf)*2)
        d2 = factor_divisors(([2,3]+wf)*2)
        hits = any((d+n) % 29 == 0 for d in d1), any((5*d+1) % 29 == 0 for d in d2)
        check(hits == expected, "Incorrect pair of exact test results")
        if hits[0]:
            denominators(p, "I", witness(tuple(qf)))
        if hits[1]:
            check(any((5*d+1) % 29 == 0 and M*M % d == 0 for d in d2), "No literal witness")
    p = inputs[-1][0]
    check((p+4) % 25 != 0 and (p+29) % 430 != 0 and prod(inputs[-1][3]) % 29 == 1,
          "Incorrect FurtherResidual certificate")
    check((p+9) % 110 == 0 and 11 % 9 != 1, "Missing offset-nine obstruction")
    r, s = 3411831155, 2337468235589902585
    check(Fraction(5,p) == sum(Fraction(1,x) for x in (p*r*s,10*r,10*s)), "Wrong scale ten")
    print("Verified opposite single hits and an H2 prime missed by both gap-29 tests.")


def check_twelve_neutral_examples():
    # Independently certified original H2 primes in SierpinskiAdaptive42.md.
    examples = (
        (235251638891369101, 516, 106016), (402349005103501, 67332, 5959232),
        (140641834232155003021, 510075, 19298296), (11206710827577721, 1125, 4574),
        (11757489444071281, 342, 2), (3086267846256241921, 96100, 70927668013),
        (238807357825161696481, 34050663, 625),
    )
    for p, e, d19 in examples:
        m19, rem = divmod(p+19, 5)
        other, rem_d = divmod(m19*m19, d19)
        a, rem_a = divmod(m19+d19, 19)
        b, rem_b = divmod(m19+other, 19)
        check(rem == rem_d == rem_a == rem_b == 0 and min(a,b) > 0 and
              Fraction(5,p) == sum(Fraction(1,v) for v in (m19,p*a,p*b)), "Wrong gap-19 split")
        M, rem = divmod(p+29, 5)
        d, remainder = divmod(M*M, e)
        check(rem == remainder == 0 and (5*e+1) % 29 == 0, "Wrong gap-29 certificate")
        y, rem_y = divmod(p*M+d, 29)
        z, rem_z = divmod(p*M+p*p*e, 29)
        check(rem_y == rem_z == 0 and min(M,y,z) > 0 and
              Fraction(5,p) == sum(Fraction(1,v) for v in (M,y,z)), "Wrong fixed denominator")
    print("All seven previously certified twelve-neutral examples split at the fixed denominator (p+29)/5.")


def main():
    counts = [missing_pairs(L) for L in range(1, 10)]
    check(all(not bad for _, bad in counts[:6]), "Single-target implication failed")
    check([len(bad) for _, bad in counts[6:]] == [4, 8, 8], "Wrong exceptions beyond 29")
    check(counts[5][0] == 252, "Wrong unit-pair count at 29")
    print("Single target verified for gaps 4, 9, 14, 19, 24, 29 with M=L*W and W coprime to the gap.")
    print("Gap 29 oriented failure patterns and maximal patterns:", gap29_patterns())
    check_twelve_neutral_examples()
    check_joint_examples()
    e29 = example(37498815901, 6, [73,17122747], [101,74255081], (False, True), True)
    e34 = example(670321, 7, [107,179], [5,26813], (True, False))
    e44 = example(84796639201, 9, [4153,453737], [3769,4499689], (True, False), True)
    print("Exact decomposition, k=29:", e29)
    print("Exact decomposition, k=34:", e34)
    print("Exact decomposition, k=44:", e44)


if __name__ == "__main__":
    main()
