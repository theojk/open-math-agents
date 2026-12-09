"""Check the two divisor tests for squarefree part 2. Requires python-flint."""

import argparse
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod

from flint import fmpz

from sierpinski_check_adaptive42 import prime_sieve, require


def mark(mask, prime, multiplier, flag):
    """Mark indices j where multiplier*j+1 is divisible by prime and >= prime²."""
    first = (prime*prime - 1 + multiplier - 1)//multiplier
    first += (-pow(multiplier, -1, prime) - first) % prime
    if first < len(mask):
        mask[first::prime] = bytes([flag]) * len(range(first, len(mask), prime))


def h2_primes(limit):
    size = max(0, (limit-1)//180 + 1)
    prime_and_head = bytearray([1]) * size
    composite_head = bytearray(size)
    for q in prime_sieve(isqrt(limit)):
        if gcd(180,q) == 1:
            mark(prime_and_head,q,180,0)
        if gcd(36,q) == 1 and q*q <= (limit+4)//5:
            if q % 4 == 3:
                mark(prime_and_head,q,36,0)
            elif q % 4 == 1:
                mark(composite_head,q,36,1)
    # The head is 1 mod 4. If any prime factor is 3 mod 4, at least two such
    # factors occur with multiplicity, so one of them is at most sqrt(head).
    for j in range(101,size):
        if prime_and_head[j] and composite_head[j]:
            yield 180*j+1


def divisors(value):
    factors = [(int(q), e) for q,e in fmpz(value).factor()]
    require(prod(q**e for q,e in factors) == value and all(fmpz(q).is_prime() for q,e in factors),
            "Incomplete prime factorization")
    ds = [1]
    for q,e in factors:
        ds = [v*q**i for v in ds for i in range(e+1)]
    return sorted(ds)


@lru_cache(maxsize=None)
def constant_divisors(n):
    return divisors(10*n*n+1)


def witness(p):
    for n in range(1, isqrt((19*p+1)//180)+1):
        modulus = 10*n
        target = -p % modulus
        for g in constant_divisors(n):
            if g % modulus == target:
                b = (p+g)//modulus
                u = (p*n+b)//g
                return n, 0, g, (2*n*b,2*b*u,2*p*n*u), 2*p*n*b*u
        value = p*p+10*n*n
        for g in divisors(value):
            if g % modulus == target:
                x,y = (p+g)//5,(p+value//g)//5
                z = p*x*y//(2*n*n)
                return n, 1, g, (x,y,z), n*z
    return None


def check_zero_row_examples():
    from sierpinski_zero_index_screen import STEP, check_zero_class

    check_zero_class()
    for j,expected in ((1,1),(126,2),(78,3),(54,5)):
        p = 1+STEP*j
        m = (p+4)//5
        factors = [(int(q),e) for q,e in fmpz(m).factor()]
        require(fmpz(p).is_prime() and sum(e for _,e in factors)>1, "Incorrect prime or head")
        require(prod(q**e for q,e in factors) == m and
                all(q%4 == 1 and fmpz(q).is_prime() for q,e in factors), "Incorrect H2 head")
        n, side, g, (x,y,z), root = witness(p)
        require(n == expected and 5*x*y*z == p*(x*y+x*z+y*z) and p*x*y*z == 2*root**2,
                "Wrong exact first index on the full historical progression")


def check(limit):
    check_zero_row_examples()
    counts = Counter()
    largest = (0,0,0)
    for p in h2_primes(limit):
        answer = witness(p)
        require(answer is not None, f"No squarefree-part-two witness at {p}")
        n, side, g, (x,y,z), root = answer
        require(min(x,y,z) > 0 and 5*x*y*z == p*(x*y+x*z+y*z), f"Incorrect split at {p}")
        require(p*x*y*z == 2*root*root, f"Incorrect squarefree part at {p}")
        counts[side] += 1
        if n > largest[0]:
            largest = (n,p,g)
    if limit == 10**9:
        require((counts[0],counts[1],largest) == (1862,286636,(814,146084041,120623059)),
                "Unexpected billion-range result")
    print(f"limit={limit}; H2 primes={sum(counts.values())}; branches={dict(counts)}; "
          f"largest first index (n, p, g)={largest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10**9)
    check(parser.parse_args().limit)
