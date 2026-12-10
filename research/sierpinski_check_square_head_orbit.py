"""Check every integral D=4 or D=16 square-head Pell candidate at p=26641."""

from math import gcd, isqrt

from sierpinski_check_adaptive42 import prime_verifier, require
from sierpinski_check_prescribed_two import divisors


def pell_pairs(bound):
    # f^2 - 5*v^2 = D/4, with e = +/- 2*v. The inverse unit decreases v
    # for v^2 >= 16*(D/4). Enumerate all seeds below that bound.
    for constant in (1,4):
        for initial_v in range(4*isqrt(constant)):
            v = initial_v
            f = isqrt(5*v*v+constant)
            if f*f != 5*v*v+constant:
                continue
            while f <= bound:
                for e in sorted({-2*v,2*v}):
                    yield f,e,4*constant
                f,v = 9*f+20*v,4*f+9*v


def check():
    u,p = 73,26641
    verify = prime_verifier({})
    verify(u)
    verify(p)
    require(p == 5*u*u-4 and p > 18001 and p % 180 == 1 and u % 4 == 1, "Invalid H2 prime")
    pairs = candidates = 0
    for f,e,defect in pell_pairs(16*(p+1)*(u+1)):
        a,b = f*u+e,f*u-e
        require(4*f*f-5*e*e == defect and min(a,b)>0, "Invalid Pell pair")
        if (f//gcd(f,e))**2 > (p+1)*b:
            continue
        pairs += 1
        for s in divisors(p*b):
            total = b+s
            candidates += 1
            hit = total*a % (f*f) == 0 and p*total % (5*s) == 0 and p*total*a % defect == 0
            require(not hit, f"Unexpected integral triple at {(f,e,defect,s)}")
    require((pairs,candidates) == (42,632), "Incomplete orbit check")
    x,y,z = 5370,799230,4768739
    require(5*x*y*z == p*(x*y+x*z+y*z) and x*y*z == (p*30*179)**2, "Wrong alternative split")
    print(f"p={p}, orbit pairs={pairs}, integral-parameter candidates={candidates}, no hit")


if __name__ == "__main__":
    check()
