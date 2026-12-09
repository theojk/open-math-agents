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


def h2_primes(limit, step=180):
    require(step > 0 and step % 180 == 0, "Invalid H2 progression")
    head_step = step//5
    size = max(0, (limit-1)//step + 1)
    prime_and_head = bytearray([1]) * size
    composite_head = bytearray(size)
    for q in prime_sieve(isqrt(limit)):
        if gcd(step,q) == 1:
            mark(prime_and_head,q,step,0)
        if gcd(head_step,q) == 1 and q*q <= (limit+4)//5:
            if q % 4 == 3:
                mark(prime_and_head,q,head_step,0)
            elif q % 4 == 1:
                mark(composite_head,q,head_step,1)
    # The head is 1 mod 4. If any prime factor is 3 mod 4, at least two such
    # factors occur with multiplicity, so one of them is at most sqrt(head).
    for j in range(18000//step+1,size):
        if prime_and_head[j] and composite_head[j]:
            yield step*j+1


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


def check_residual(limit, step):
    # In the first test g depends only on n. Solve step*j+1 = -g mod 10n
    # once for all the primes in the progression.
    missing = {(p-1)//step for p in h2_primes(limit, step)}
    total = len(missing)
    max_j = (limit-1)//step
    for n in range(1,12001):
        common = gcd(10*n,step)
        period = 10*n//common
        inverse = pow(step//common,-1,period)
        for g in constant_divisors(n):
            if (g+1) % common:
                continue
            first_j = (-(g+1)//common)*inverse % period
            for j in range(first_j,max_j+1,period):
                if j not in missing:
                    continue
                p = 1+step*j
                b = (p+g)//(10*n)
                u = (p*n+b)//g
                check_witness(p,2*n*b,2*b*u,2*p*n*u,2*p*n*b*u)
                missing.remove(j)
    linear_hits = total-len(missing)
    full_search = 0
    for j in sorted(missing):
        p = 1+step*j
        for n in range(1,129):
            value, modulus = p*p+10*n*n, 10*n
            g = next((d for d in range(-p % modulus,12000,modulus)
                      if d > 0 and value % d == 0), None)
            if g:
                x,y = (p+g)//5,(p+value//g)//5
                z = p*x*y//(2*n*n)
                check_witness(p,x,y,z,n*z)
                break
        else:
            full_search += 1
            answer = witness(p)
            require(answer is not None, f"No squarefree-part-two witness at {p}")
            _,_,_,(x,y,z),root = answer
            check_witness(p,x,y,z,root)
    short_hits = len(missing)-full_search
    if limit == 10**12:
        require((total,linear_hits,short_hits,full_search) == (189850,187920,1821,109),
                "Unexpected residual progression count")
    print(f"step={step}; limit={limit}; H2 primes={total}; linear={linear_hits}; "
          f"small quadratic divisors={short_hits}; full search={full_search}")


def check_witness(p,x,y,z,root):
    require(min(x,y,z) > 0 and 5*x*y*z == p*(x*y+x*z+y*z), f"Incorrect split at {p}")
    require(p*x*y*z == 2*root*root, f"Incorrect squarefree part at {p}")


def check(limit, step):
    check_zero_row_examples()
    if step == 278460:
        check_residual(limit,step)
        return
    counts = Counter()
    largest = (0,0,0)
    for p in h2_primes(limit, step):
        answer = witness(p)
        require(answer is not None, f"No squarefree-part-two witness at {p}")
        n, side, g, (x,y,z), root = answer
        check_witness(p,x,y,z,root)
        counts[side] += 1
        if n > largest[0]:
            largest = (n,p,g)
    if step == 180 and limit == 10**9:
        require((counts[0],counts[1],largest) == (1862,286636,(814,146084041,120623059)),
                "Unexpected billion-range result")
    print(f"step={step}; limit={limit}; H2 primes={sum(counts.values())}; branches={dict(counts)}; "
          f"largest first index (n, p, g)={largest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10**9)
    parser.add_argument("--step", type=int, choices=(180,278460), default=180)
    args = parser.parse_args()
    check(args.limit, args.step)
