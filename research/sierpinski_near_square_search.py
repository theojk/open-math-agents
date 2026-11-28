"""Exhaust the shifted-factor certificates for a given denominator p.

Write p = 5*d*D + w with 1 <= d < D and w > 0. Seek positive t, r, s
such that w*r*t = d*(5*r+t)+1 and (5*D-w*t)*s = D*t+1. For h=D-d
these equations give 5*h*w*r*s = p*(r+s)+h. The unit denominators
are p*w*r*s, h*w*r and h*w*s. This includes odd and even h.
"""

from math import isqrt

from sierpinski_twelve_test_example import certified_prime


def divisors(n):
    for a in range(1, isqrt(n) + 1):
        if n % a == 0:
            yield a
            if a != n // a:
                yield n // a


def witnesses(p):
    # w = 5*d/t + d/r + 1/(r*t) <= 6*d+1, while 5*d*D < p.
    for d in range(1, isqrt((p - 1) // 5) + 1):
        min_D = max(d + 1, (p - 6*d - 2) // (5*d) + 1)
        max_D = (p - 1) // (5*d)
        for D in range(min_D, max_D + 1):
            w = p - 5*d*D
            # (w*r-d)*(w*t-5*d) = 5*d^2+w, with both factors positive.
            product = 5*d*d + w
            for U in divisors(product):
                t, rem_t = divmod(U + 5*d, w)
                r, rem_r = divmod(product // U + d, w)
                if rem_t or rem_r:
                    continue
                V = 5*D - w*t
                if V <= 0:
                    continue
                s, rem_s = divmod(D*t + 1, V)
                if not rem_s:
                    yield d, D, w, t, r, s


def verify_certificate(p, values):
    d, D, w, t, r, s = values
    h = D - d
    if min(d, h, w, t, r, s) <= 0 or 5*d*D + w != p:
        raise ValueError("Invalid positive factor parameters")
    if w*r*t != d*(5*r + t) + 1 or (5*D - w*t)*s != D*t + 1:
        raise ValueError("Invalid shifted factors")
    x, y, z = p*w*r*s, h*w*r, h*w*s
    if 5*x*y*z != p*(x*y + x*z + y*z):
        raise ValueError("Incorrect unit fractions")


if __name__ == "__main__":
    examples = (
        (5847661, (37, 73, 433), [(663, 1764, 1, 7333, 1210, 8699)]),
        (39541321, (5, 1581653), []),
    )
    for p, factors, expected in examples:
        cofactor = 1
        for q in factors:
            if q % 4 != 1 or not certified_prime(q):
                raise ValueError("Invalid H2 cofactor factorization")
            cofactor *= q
        if 5*cofactor != p + 4 or p % 278460 != 1 or not certified_prime(p):
            raise ValueError("Invalid H2 example")
        found = list(witnesses(p))
        if found != expected:
            raise ValueError(f"Unexpected shifted-factor certificates for {p}: {found}")
        for values in found:
            verify_certificate(p, values)
        print(f"H2 prime {p}: {len(found)} shifted-factor certificates")

    # A nonsquare cofactor with an even h on the residual progression.
    verify_certificate(78198655920841, (3954709, 3954711, 346, 57149,
                                        25111962738, 226007778940))
