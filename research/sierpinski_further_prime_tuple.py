"""Verify a prime-tuple obstruction inside the further H2 residual class.

For q=q0+step*n and p=278460q+1, impose simultaneous primality on 683
linear and two quadratic polynomials. Under that condition the 675 pairs
from SierpinskiLargePrimeCofactor all miss, all twelve earlier quotient
tests are neutral, and both offsets 29 and 34 miss even at the literal
Type II first denominator. Every member splits at the first denominator
(p+24)/5 by SierpinskiOffset24.decomposition_on_1021.

The checks of local admissibility and divisor residues are unconditional.
Infinitely many simultaneous primes would follow from Schinzel's hypothesis H.
Dickson's conjecture suffices for the conclusions involving linear polynomials.
"""

from math import gcd, isqrt

from sierpinski_swap_prime_tuple import C, aligned_forms, divisors


Q0 = int(
    "177493821660539096349250811588716499027445595600177934209877"
    "463931950327897462075711632012819453226025688127584429411945"
    "323509264849784327236660907418547102417376738875749116489845"
    "86461115461088863694252418684479419393"
)
STEP = int(
    "283817178845994622711146469463049731699526550216756975196221"
    "168672784599138380113204646294173978247064777637120462156674"
    "442323177049580581083205340020425043747760689650191557597104"
    "66179175338573872746624748481640320000"
)
P0 = 5 * C * Q0 + 1
P_STEP = 5 * C * STEP
B29 = {1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25}

# Each row specifies (a*p²+b*p+c)/denominator and its divisor modulus.
QUOTIENTS = (
    (0, 1, 4, 5, 4), (0, 4, 1, 5, 4),
    (0, 1, 9, 10, 9), (0, 9, 1, 10, 9),
    (0, 1, 14, 15, 7), (0, 14, 1, 15, 7),
    (0, 5, 1, 6, 5), (0, 20, 1, 21, 5),
    (0, 1, 5, 6, 5), (0, 1, 20, 21, 5),
    (1, 0, 5, 6, 5), (1, 0, 20, 21, 5),
    (0, 29, 1, 30, 29),
    (0, 1, 34, 35, 34), (0, 34, 1, 35, 34),
)


def quotient_form(a, b, c, denominator):
    terms = (a * P_STEP**2, (2 * a * P0 + b) * P_STEP, (a * P0 + b) * P0 + c)
    if any(x % denominator for x in terms):
        raise ValueError("Quotient has nonintegral coefficients")
    x, y, z = (value // denominator for value in terms)
    fixed = gcd(gcd(x, y), z)
    return fixed, (x // fixed, y // fixed, z // fixed)


def square_divisor_residues(modulus, prime_residues):
    """All divisors of M² modulo k, one factor occurrence at a time."""
    residues = {1}
    for u in prime_residues:
        residues = {v * factor % modulus for v in residues for factor in (1, u, u*u)}
    return residues


def check_offset(k, p_residue, factor_residues, literal):
    m = 1
    for u in factor_residues:
        m = m * u % k
    targets = {(-m) % k}
    if literal:
        targets.add((-p_residue * m) % k)
    if targets & square_divisor_residues(k, factor_residues):
        raise ValueError(f"Unexpected divisor witness at offset {k}")


def verify():
    pairs = aligned_forms(Q0, STEP)
    forms = {(0, STEP, Q0), (0, P_STEP, P0)}
    forms.update((0, a, b) for _, a, b in pairs.values())
    if len(forms) != 677:
        raise ValueError("Repeated linear polynomial")
    if P_STEP % 20884500 or P0 % 20884500 != 11973781 or (P0 + 4) % 25 == 0:
        raise ValueError("Invalid cofactor-five congruences")
    if P_STEP % 430 or (P0 + 29) % 430 != 420:
        raise ValueError("Unexpected offset-29 progression")

    contents = []
    for a, b, c, den, modulus in QUOTIENTS:
        fixed, form = quotient_form(a, b, c, den)
        x, y, z = form
        if x % modulus or y % modulus:
            raise ValueError("Variable prime has no fixed residue")
        allowed = B29 if modulus == 29 else {1}
        for d in divisors(fixed):
            if d % modulus not in allowed or d * z % modulus not in allowed:
                raise ValueError(f"Quotient {(a, b, c, den)} has an excluded divisor")
        forms.add(form)
        contents.append(fixed)
    if contents[0] != 278501 or any(278501 % d == 0 for d in range(2, isqrt(278501) + 1)):
        raise ValueError("Incorrect prime factor in the H2 head")
    if contents[-3:] != [5, 1, 1]:
        raise ValueError("Unexpected fixed factors at offsets 29 and 34")

    # At offset 29 the Type I budget is 2*3*5 times a prime of residue 6.
    # The Type II budget is 2*3 times a prime of residue 5.
    fixed, form = quotient_form(0, 1, 29, 30)
    if fixed != 1 or tuple(c % 29 for c in form) != (0, 0, 5):
        raise ValueError("Incorrect Type II quotient at offset 29")
    i29 = quotient_form(0, 29, 1, 30)[1]
    if tuple(c % 29 for c in i29) != (0, 0, 6) or P0 % 29 != 5:
        raise ValueError("Incorrect Type I quotient at offset 29")
    forms.add(form)
    check_offset(29, 5, (2, 3, 5, 6), literal=False)
    check_offset(29, 5, (2, 3, 5), literal=True)
    if P0 % 34 != 1 or P_STEP % 34:
        raise ValueError("Incorrect progression modulo 34")
    check_offset(34, 1, (7, 1), literal=True)

    # Each quadratic has negative discriminant, hence is irreducible over Q.
    for a, b, c in forms:
        if gcd(gcd(a, b), c) != 1 or a < 0 or b <= 0 or c <= 0 or (a and b*b >= 4*a*c):
            raise ValueError("Unexpected content, sign, or discriminant")
    total_degree = sum(2 if a else 1 for a, _, _ in forms)
    if (len(forms), total_degree) != (685, 687):
        raise ValueError("Incomplete tuple")
    for ell in range(2, total_degree + 1):
        if any(ell % d == 0 for d in range(2, isqrt(ell) + 1)):
            continue
        reduced = [(a % ell, b % ell, c % ell) for a, b, c in forms]
        if not any(all(((a*t + b)*t + c) % ell for a, b, c in reduced) for t in range(ell)):
            raise ValueError(f"Local obstruction at prime {ell}")
    # Above the total degree, the union of the roots cannot fill the field.

    # The offset-24 identity applies to the entire progression, regardless of primality.
    if P_STEP % 1320 or P0 % 1320 != 1021:
        raise ValueError("The offset-24 identity does not cover the progression")

    # k=(p+10)/612649, s=61265*k-1 gives 1+s=61265*k and 10*s=p+k.
    h = 61265
    f = 10*h - 1
    if P_STEP % f or (P0 + 10) % f or not C < h < Q0:
        raise ValueError("The independent Type II construction does not apply")
    return len(forms), total_degree


if __name__ == "__main__":
    count, degree = verify()
    print(f"Verified {count} admissible forms of total degree {degree} and 675 pair exclusions.")
    print("Schinzel's hypothesis H would give infinitely many further residual H2 primes here.")
