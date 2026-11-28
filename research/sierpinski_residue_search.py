"""Find identities for entire arithmetic progressions in the prime normal form.

For p = base + modulus*t, return the classes of t modulo the chosen factor.
A hit names an identity valid throughout that class. A miss only records that
these identities, with periods dividing modulus*factor, supplied no witness.
The prime is assumed larger than every prime factor of that period.

The identities specialize the Type I and II parametrizations in Section 2
of Pomerance and Weingartner, Exceptions to the Erdős–Straus–Schinzel
conjecture (https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf).
In both types r+s=k*h. The three denominators are (p*w*r*s,w*h*r,w*h*s)
in Type I and (w*r*s,p*w*h*r,p*w*h*s) in Type II.

Run: python research/sierpinski_residue_search.py 16380 17
"""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import gcd

from sierpinski_h2_scan import divisors, prime_factors


@lru_cache(maxsize=8192)
def factors_of(n):
    return tuple(sorted(divisors(Counter(prime_factors(n)))))


def residue_cover(modulus, factor, base=1):
    if modulus <= 0 or modulus % 5 or base % 5 != 1 or factor < 2:
        raise ValueError("Use a positive multiple of 5, base = 1 mod 5, and factor >= 2.")
    period = modulus * factor
    candidates = {j for j in range(factor) if gcd(base + modulus*j, period) == 1}
    hits = {}

    def record(m, residue, certificate):
        # m divides period. Solve modulus*j = residue-base modulo m.
        g = gcd(modulus, m)
        if (residue-base) % g:
            return
        step = m // g
        first = (residue-base) // g * pow(modulus // g, -1, step) % step
        for j in range(first, factor, step):
            if j in candidates:
                hits.setdefault(j, certificate)

    for x in factors_of(period // 5):
        m = 5*x
        for r in factors_of(x):
            s = x // r
            if r > s:
                break
            # Fix both r,s. The multiplier w is allowed to grow with p.
            for k in factors_of(r+s):
                if k % 5 == 4 and gcd(k, m) == 1:
                    record(m, -k, ("fixed II", r, s, k))
                    record(m, -pow(k, -1, m), ("fixed I", r, s, k))

        # For f*k = 5*x*r+1, one factor is smaller than m=5*x because
        # r <= x. Both residues are fixed by p: f = -p and f*k = 1 mod m.
        # Test the two least positive residues directly, without factoring
        # 5*x*r+1, which can be quadratic in the period.
        possible_factors = {}
        for j in candidates.difference(hits):
            residue = -(base+modulus*j) % m
            possible_factors[j] = residue, pow(residue, -1, m)
        for r in factors_of(x):
            w = x // r
            # Write s=k*h-r. In Type I, f*k=5*r^2*w+1 and p=5*r*w*h-f.
            product = 5*x*r+1
            for j, (first_f, first_k) in possible_factors.items():
                if product % first_f == 0:
                    hits.setdefault(j, ("affine I", r, w, product//first_f))
                elif product % first_k == 0:
                    hits.setdefault(j, ("affine I", r, w, first_k))
            # Type II gives p=5*r*w*k*h-5*r^2*w-k.
            for k in factors_of(period // m):
                if k % 5 == 4:
                    record(m*k, -5*x*r-k, ("affine II", r, w, k))

    for m in factors_of(period):
        if m % 5 != 4:
            continue
        # The same Type II identity, now with fixed h and varying k.
        c = (m+1) // 5
        for r in factors_of(c):
            for w in factors_of(c // r):
                record(m, -5*r*r*w, ("variable k, II", r, w, c//(r*w)))

    # For variable r, write r(t)=r0+step*t with step=period/(5*w*h).
    # The numerator 5*w*r(t)^2+1 must be divisible by f for every t.
    # Its value and first two forward differences at 0 give the exact tests
    # f | 5*w*r0^2+1, f | step*(2*r0+step), and f | 2*step^2. The first
    # test makes 5*w and r0 units modulo f, so 5*w cancels in the differences.
    # Twice the first difference (after cancellation) minus the second
    # yields 4*r0*step, hence f | 4*step. When step is 2 modulo 4, the
    # differences can allow 8 | f because r0 is odd for even f.
    for z in factors_of(4*period // 5):
        for f in factors_of(z):
            b = z // f
            divisor = 5*b
            # A prime common to f and divisor would divide any matching p
            # as well as the period.
            if f % 5 != 4 or gcd(f, divisor) != 1:
                continue
            step, remainder = divmod(period, divisor)
            if remainder or 2*step**2 % f:
                continue
            w_can_vary = step % f == 0
            for j in candidates.difference(hits):
                p = base + modulus*j
                initial, remainder = divmod(p+f, divisor)
                if remainder or step*(2*initial+step) % f:
                    continue
                for h in factors_of(b):
                    other = b // h
                    # In both cases p=5*r*w*h-f and f*k=5*r^2*w+1.
                    # For varying w, require f | step as the numerator is linear.
                    if w_can_vary and (other*p+h) % f == 0:
                        hits[j] = ("variable w, I", other, h, f)
                        break
                    # For varying r, the differences passed. Test the value at 0.
                    if (5*other*initial**2+1) % f == 0:
                        hits[j] = ("variable r, I", other, h, f)
                        break

    return sorted(candidates.difference(hits)), hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int)
    parser.add_argument("factor", type=int)
    parser.add_argument("--base", type=int, default=1)
    args = parser.parse_args()
    misses, certificates = residue_cover(args.modulus, args.factor, args.base)
    for j, certificate in sorted(certificates.items()):
        print(j, *certificate)
    print("Remaining unit classes:", misses)
