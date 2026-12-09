"""Exact witnesses and an exhaustive failure for the Gaussian divisor test."""

from fractions import Fraction
from math import gcd, isqrt, lcm, prod

from sierpinski_check_adaptive42 import prime_verifier, require
from sierpinski_zero_index_screen import STEP, check_zero_class


P = 15679081887035870960825653962501790835217902539425970586256001
CERTIFICATES = {
    5105101: (10, (2, 2, 3, 5, 5, 7, 11, 13, 17)),
    8234183: (5, (2, 11, 19, 19699)),
    95414651: (2, (2, 5, 5, 73, 26141)),
    101240749: (14, (2, 2, 3, 3, 7, 43, 9343)),
    1034388473: (3, (2, 2, 2, 13, 29, 59, 5813)),
    2068776947: (2, (2, 1034388473)),
    53788200623: (5, (2, 13, 2068776947)),
    32610934657142461: (6, (2, 2, 3, 3, 3, 3, 5, 2887, 34157, 204137)),
    189983243439990840347: (2, (2, 13, 691, 196597, 53788200623)),
    P: (61, (2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 7, 11, 13, 17, 19,
             23, 29, 37, 43, 8234183, 101240749, 95414651, 189983243439990840347)),
}
prove_prime = prime_verifier(CERTIFICATES)


def check_split(p, denominators):
    require(min(denominators) > 0, "Nonpositive denominator")
    require(sum(Fraction(1, n) for n in denominators) == Fraction(5, p), "Wrong sum")


def check_head(p, x, y, divisor):
    prove_prime(p)
    prove_prime(divisor)
    m = (p + 4) // 5
    require(p > 18001 and p % 180 == 1 and p + 4 == 5 * m, "Wrong H2 progression")
    require(m == x*x + y*y and m % 2 == 1 and gcd(x, y) == 1, "Wrong primitive norm")
    require(1 < divisor < m and m % divisor == 0, "Missing proper head divisor")


def check_long_seed():
    check_zero_class()
    a = 1252161406809676072793362413134
    d, q = 1429, 109
    C = (5*d*d - 3) // 2
    p = 10*a*(a+1) + C
    require(p == P and (p-1) % STEP == 0, "Incorrect full row period")
    prove_prime(379)
    require((p*p+10) % 379 == (p+379) % 10 == 0 and gcd(p, lcm(STEP,379)) == 1,
            "Incorrect index-one seed")
    z = 2*a + 1
    check_head(p, (z-d)//2, (z+d)//2, 41)
    A, B = C+10*(a+1)**2, C+10*a*a
    g, rem = divmod(A, q)
    h = B*q
    require(rem == 0 and g*h == p*p + 10*C and q % 5 == 4, "Incorrect factors")
    require((a*(q+1)+1)**2 % C == 0, "Missing congruence")
    x, y = (p+g)//5, (p+h)//5
    z, rem = divmod(p*x*y, 2*C)
    require(rem == 0 and 5*x == p+g and 5*y == p+h, "Nonintegral witness")
    check_split(p, (x,y,z))
    prove_prime(C)
    step = lcm(STEP, g, 10*C)
    require(gcd(step, p) == 1, "Progression not reduced")
    next_p = p + step
    next_h, rem = divmod(next_p**2 + 10*C, g)
    require(rem == 0, "Fixed divisor lost")
    x, y = (next_p+g)//5, (next_p+next_h)//5
    z, rem = divmod(next_p*x*y, 2*C)
    require(rem == 0, "Nonintegral lifted denominator")
    check_split(next_p, (x,y,z))


def check_quartic():
    u = 10687
    p = (5*u**4+117)//2
    check_head(p, (u*u-5)//2, (u*u+5)//2, 13)
    U, V = u*u+4*u+8, u*u-4*u+8
    require(2*p+203 == 5*U*V and (V+1) % 2030 == 0, "Quartic factorization")
    check_split(p, (U*(V+1)//2, p*(V+1)//5, p*U*(V+1)//203))


def check_miss():
    p = 20161
    check_head(p, 8, 63, 37)
    m = (p+4)//5
    reps = {(x,isqrt(m-x*x)) for x in range(1,isqrt(m//2)+1) if isqrt(m-x*x)**2 == m-x*x}
    require(reps == {(8,63),(28,57)}, "Incomplete Gaussian representations")
    factors = {
        7561: (11, 1801, 20521), 12601: (19891, 20441),
        2101: (19, 59, 349, 1039), 18061: (19, 1069, 20021),
    }
    checked = set()
    for x,y in reps:
        for d in (y-x,y+x):
            C = (5*d*d-3)//2
            fs = factors[C]
            checked.add(C)
            require(prod(fs) == p*p+10*C and len(set(fs)) == len(fs), "Incorrect factorization")
            divisors = [1]
            for prime in fs:
                prove_prime(prime)
                divisors += [v*prime for v in divisors]
            for g in divisors:
                if g % 5 == 4:
                    h = (p*p+10*C)//g
                    X,Y = (p+g)//5,(p+h)//5
                    require(p*X*Y % (2*C) != 0, "Unexpected budget solution")
    require(checked == factors.keys(), "Untested orientation")
    check_split(p, (4035,5810690,18907900423926))


def check_nearby_misses():
    # Enumerate sorted triples independently of the prescribed-part divisor test.
    for p,expected_count in ((7561,32),(24841,81)):
        prove_prime(p)
        count = 0
        for x in range(p//5+1,3*p//5+1):
            D, gap = p*x, 5*x-p
            remaining = x
            factors = [(p,2)]
            for q in range(2,isqrt(x)+1):
                e = 0
                while remaining % q == 0:
                    remaining //= q
                    e += 1
                if e:
                    factors.append((q,2*e))
            if remaining > 1:
                factors.append((remaining,2))
            ds = [1]
            for q,e in factors:
                ds = [v*q**i for v in ds for i in range(e+1)]
            for d in ds:
                if d > D:
                    continue
                y, ry = divmod(D+d,gap)
                z, rz = divmod(D+D*D//d,gap)
                if ry or rz or x > y:
                    continue
                check_split(p,(x,y,z))
                product = p*x*y*z
                require(2*isqrt(product//2)**2 != product, "Unexpected squarefree part two")
                count += 1
        require(count == expected_count, "Incomplete sorted triple enumeration")


def check_prescribed_parts():
    p = 19801
    prove_prime(p)
    require((p+4)//5 == 17*233 and p % 180 == 1, "Incorrect H2 seed")
    for k,s,g in ((1,2,89), (2,1,19), (5,38,149), (7,1,9), (15,1,74)):
        t = k*s*s
        h, rem = divmod(p*p+5*t, g)
        require(rem == 0 and (g+p) % (5*k*s) == 0, "Ineligible divisor")
        x, y = (p+g)//5, (p+h)//5
        z, rem = divmod(p*x*y, t)
        require(rem == 0 and p*x*y*z == k*(s*z)**2, "Wrong prescribed part")
        check_split(p, (x,y,z))


if __name__ == "__main__":
    check_prescribed_parts()
    check_nearby_misses()
    check_long_seed()
    check_quartic()
    check_miss()
    print("Verified both H2 primes, the full 927-row period, the lifted witness, and the miss at 20161.")
