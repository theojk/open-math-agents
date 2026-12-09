"""Check an original H2 prime in the cyclotomic family and its three denominators."""

from fractions import Fraction
from math import gcd, lcm

from sierpinski_check_adaptive42 import prime_verifier, require
from sierpinski_zero_index_screen import BASE, L, check_zero_class


CERTIFICATES = {
    3423683: (2, (2, 29, 59029)),
    5463217: (13, (2, 2, 2, 2, 3, 3, 11, 3449)),
    11559534323: (2, (2, 7, 4283, 192781)),
    160152790673: (6, (2, 2, 2, 2, 7, 43, 4871, 6827)),
    320305581347: (2, (2, 160152790673)),
    462134614247: (5, (2, 19, 19, 2543, 251701)),
    35649603852133: (2, (2, 2, 3, 257, 11559534323)),
    303880734745057: (5, (2, 2, 2, 2, 2, 3, 3, 7, 44027, 3423683)),
    2397941088196019350102261711: (12, (2, 3, 5, 7, 320305581347, 35649603852133)),
    10368878092998468040520502391227256637304064812139724406060215889505298854333172748031541771907841010403320520530923531602850252038000001: (79, (2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 7, 7, 11, 11, 13, 17, 19, 23, 29, 37, 43, 223, 463, 12601, 12601, 12601, 5463217, 5463217, 5463217, 462134614247, 462134614247, 462134614247, 303880734745057, 2397941088196019350102261711)),
}


def main():
    check_zero_class()
    mod = 4683 * 3125
    step = lcm(mod, BASE*L)
    u = 11*step-1
    v = u**3
    p = 10*v*v + 10*v + 1
    prove = prime_verifier(CERTIFICATES)
    prove(p)
    prove(2749)
    head = (p+4)//5
    require(head == v*v + (v+1)**2 and gcd(v, v+1) == 1 and head % 2 == 1,
            "Wrong primitive sum of squares")
    require(p > 18001 and p % 180 == 1 and head > 2749 and head % 2749 == 0,
            "Wrong H2 head")
    require((p-1) % (BASE*L) == 0, "Index does not avoid all 927 rows")
    require((p+9)//10 == u**6+u**3+1 and u % 3 == 2, "Wrong cyclotomic budget")

    k = 5*u+4
    B = 2*v*(u*u-u+1)+1
    M = (u+1)*B
    r, s = 4683, 3125*B
    w, rem = divmod(u+1, mod)
    h = 1250*u**4 - 2250*u**3 + 3050*u*u - 2440*u + 1952
    require(rem == 0 and M == w*r*s and k*h == r+s and 5*M == p+k, "Invalid family witness")
    y, z = p*w*r*h, p*w*s*h
    require(min(M,y,z) > 0 and Fraction(5,p) == sum(Fraction(1,d) for d in (M,y,z)),
            "Invalid unit fractions")
    period = lcm(5*r*s, BASE*L)
    increment = period//(5*r*s)
    require(gcd(p, period) == 1 and increment * 5*r*s == period and period % (BASE*L) == 0,
            "Invalid progression through the H2 seed")
    p1, w1 = p+period, w+increment
    x1, y1, z1 = w1*r*s, p1*w1*r*h, p1*w1*s*h
    require(5*x1 == p1+k and Fraction(5,p1) == sum(Fraction(1,d) for d in (x1,y1,z1)),
            "Incorrect extension of the family")
    print(f"Verified {len(str(p))}-digit H2 prime, zero index modulo {L}, gap {k}.")
    print(f"u={u}, p={p}")


if __name__ == "__main__":
    main()
