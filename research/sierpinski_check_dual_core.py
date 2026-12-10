"""Check decompositions of 5/p with a prescribed squarefree part of XYZ."""

from argparse import ArgumentParser

from sierpinski_check_adaptive42 import require
from sierpinski_check_prescribed_two import divisors, h2_primes


def cube_root(n):
    low, high = 0, 1
    while high**3 <= n:
        high *= 2
    while high-low > 1:
        mid = (low+high)//2
        if mid**3 <= n:
            low = mid
        else:
            high = mid
    return low


def parameters(p,k):
    """Complete for prime p coprime to 10*k and positive squarefree k."""
    for n in range(1,cube_root(6*p//(5*k))+1):
        modulus = 5*k*n
        value = p+modulus*n
        for f in divisors(value):
            if (f+1) % modulus == 0:
                g = value//f
                return n, n, (p+g)//modulus, (f+1)//modulus
        value = modulus*p*n+1
        for f in divisors(value):
            if (f+1) % modulus == 0:
                return n, (f+1)//modulus, (value//f+1)//modulus, n
        size, remainder = divmod(p+n,5*k)
        if remainder == 0:
            for a in divisors(size):
                b = size//a
                if (a+b) % n == 0:
                    return n, a, b, (a+b)//n
    return None


def check_witness(p,k,params):
    n,a,b,c = params
    x,y,z = k*a*b,p*k*a*c,p*k*b*c
    require(min(x,y,z)>0 and (5*x-p)*c == a+b, "Wrong normal form")
    require(5*x*y*z == p*(x*y+x*z+y*z), "Wrong sum")
    require(x*y*z == k*(p*k*a*b*c)**2, "Wrong denominator product")
    return n


NEUTRAL = (
    235251638891369101,402349005103501,140641834232155003021,11206710827577721,
    11757489444071281,3086267846256241921,238807357825161696481,
)


def check_mixed_square_head():
    from sierpinski_check_adaptive42 import prime_verifier

    certificates = {
        2658059: (2, (2, 13, 102233)),
        295076248211: (2, (2, 5, 281, 2081, 50461)),
        76864347569861280001: (28, (2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 11, 11, 11, 13, 17, 19, 23, 29, 37, 43)),
        29540639636702198302319635691890612800001: (67, (2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 5, 7, 7, 11, 11, 11, 13, 17, 19, 23, 29, 37, 43, 2658059, 295076248211)),
        8212252721: (3, (2, 2, 2, 2, 5, 7, 317, 46261)),
        26474452875216650304001: (31, (2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 7, 11, 13, 17, 19, 23, 29, 37, 43, 6379)),
        3504483275210335810761523671299868628583040001: (31, (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 5, 7, 7, 11, 13, 17, 19, 23, 29, 37, 43, 67, 157, 839, 6379, 182641, 8212252721)),
    }
    verify_prime = prime_verifier(certificates)
    u = 76864347569861280001
    p = 5*u*u-4
    verify_prime(u)
    verify_prime(p)
    require(u % 4 == 1 and u % 21 == 13 and (p-1) % 518781409218072000 == 0,
            "Mixed square head outside the claimed H2 class")
    r = (5*u*u-3*u-1)//7
    s = (5*u*u+7*u+3)//3
    x,y,z = 2*r,2*s,p*r*s
    require(min(x,y,z)>0 and 5*x*y*z == p*(x*y+x*z+y*z), "Wrong square-head split")
    require(p*x*y*z == (2*p*r*s)**2, "Wrong Type I square product")

    u = 26474452875216650304001
    p = 5*u*u-4
    verify_prime(u)
    verify_prime(p)
    t, remainder = divmod(u-172321,172560)
    require(remainder == 0 and u % 518781409218072000 == 1, "Wrong divisor-719 class")
    x = 57520*(t+1)*(3*u+2)
    y = 144*p*(t+1)
    z = 32355*p*(t+1)*(3*u+2)
    require(min(x,y,z)>0 and 5*x*y*z == p*(x*y+x*z+y*z), "Wrong divisor-719 split")
    require(((p+9)//10) % 137 == 0 and 137 % 9 != 1, "Wrong prior offset-nine hit")


def check_examples():
    check_mixed_square_head()
    for p,expected in zip(NEUTRAL,(3,4,3,3,4,3,3)):
        require(check_witness(p,1,parameters(p,1)) == expected,"Wrong first neutral index")
        check_witness(p,2,parameters(p,2))
    require(parameters(19801,2) is None, "Unexpected squarefree-part-two decomposition")
    check_witness(19801,1,parameters(19801,1))
    require(parameters(35281,1) is None, "Unexpected square-product decomposition")
    require(5*7057-4 == 35281 and all(7057%d for d in range(2,85)), "Wrong prime head")


def check_range(limit,step):
    count = 0
    record = (0,0)
    for p in h2_primes(limit,step):
        answer = parameters(p,1)
        require(answer is not None, f"No square-product witness at {p}")
        n = check_witness(p,1,answer)
        if n > record[0]:
            record = n,p
        count += 1
    expected = {(10**9,180):(288498,(24,66336661)), (10**10,180):(2528024,(24,66336661)),
                (10**12,278460):(189850,(13,15566470921))}
    if (limit,step) in expected:
        require((count,record) == expected[limit,step], "Incomplete range")
    print(f"step={step}, limit={limit}, square products={count}, largest first index={record}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit",type=int,default=10**9)
    parser.add_argument("--step",type=int,choices=(180,278460),default=180)
    args = parser.parse_args()
    check_examples()
    check_range(args.limit,args.step)
