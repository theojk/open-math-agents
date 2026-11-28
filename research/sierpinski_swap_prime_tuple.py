"""Verify an admissible prime tuple on which the 675 divisor tests all fail.

Set C=55692 and p=5Cq+1. For coprime r,h with rh dividing C, a witness
needs d | hp+r with d=-1 modulo 5rh. Its complementary divisor would be
-(r+h) modulo 5rh, because p=1 modulo 5rh. On the progression below,
hp+r is a fixed integer F times a primitive linear polynomial. If that
polynomial is prime, at least one of the two complementary divisors divides F.
The checks rule out both residues for every divisor of every F.

Dickson's prime-tuples conjecture would give infinitely many simultaneous
prime values. This is the only conjectural step. For those values the
large-cofactor theorem makes the 675 pairs exhaustive within rh | (p-1)/5.
The head (p+4)/5 equals five times a prime of residue one modulo four,
so p is in parent H2. The congruence in SierpinskiFiveCofactor gives
a decomposition on this entire progression.

See SierpinskiLargePrimeCofactor.lean and SierpinskiFiveCofactor.lean.
The prime-tuples conjecture is stated in Maynard, Dense clusters of primes
in subsets, section 1 (https://arxiv.org/abs/1405.2593).
"""

from math import gcd, isqrt


C = 55692
Q0 = int(
    "821816107594199493487082049207490018320279154559328900943588"
    "843180049231501247498016553325154450849333022136564948967949"
    "458031318454004511650934318155262166609378611807055184620379"
    "39198809385819456267"
)
STEP = int(
    "149318438869222316235729714894440544523439563548049540344936"
    "411145875530579197912820361806543164823209716233288148488676"
    "111565055143268304635336415114653978592702488672850275989799"
    "605159812955837920000"
)


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d * d != n:
                yield n // d


def aligned_forms(q0, step):
    """Split each hp+r into its fixed content and its primitive linear part."""
    p0 = 5 * C * q0 + 1
    p_step = 5 * C * step
    pairs = {}
    for r in divisors(C):
        for h in divisors(C // r):
            if gcd(r, h) != 1:
                continue
            modulus = 5 * r * h
            slope, intercept = h * p_step, h * p0 + r
            fixed = gcd(slope, intercept)
            if any((d + 1) % modulus == 0 or (d + r + h) % modulus == 0
                   for d in divisors(fixed)):
                raise ValueError(f"Fixed divisor supplies a target for {(r, h)}")
            pairs[r, h] = (fixed, slope // fixed, intercept // fixed)
    if len(pairs) != 675:
        raise ValueError("Incomplete enumeration of coprime pairs")
    return pairs


def verify():
    p0 = 5 * C * Q0 + 1
    p_step = 5 * C * STEP
    pairs = aligned_forms(Q0, STEP)
    fixed, a, b = pairs[4, 1]
    if fixed != 25 or a % 4 or b % 4 != 1:
        raise ValueError("The head does not have the required H2 factorization")
    forms = [(STEP, Q0), (p_step, p0)] + [(a, b) for _, a, b in pairs.values()]

    if len(forms) != 677 or len(set(forms)) != 677:
        raise ValueError("Incorrect number of distinct linear forms")
    if not all(a > 0 and b > 0 and gcd(a, b) == 1 for a, b in forms):
        raise ValueError("Every linear form must be primitive and positive")
    for ell in range(2, len(forms) + 1):
        if any(ell % d == 0 for d in range(2, isqrt(ell) + 1)):
            continue
        roots = {-b * pow(a, -1, ell) % ell for a, b in forms if a % ell}
        if len(roots) == ell:
            raise ValueError(f"Prime {ell} obstructs simultaneous primality")
    # Beyond the tuple length, each primitive linear form excludes at most one class.
    if p_step % 20884500 or p0 % 20884500 != 18656821 or (p0 + 4) % 25:
        raise ValueError("The independent five-cofactor decomposition does not apply")
    return len(forms)


if __name__ == "__main__":
    print(f"Verified {verify()} admissible linear forms and 675 divisor exclusions.")
    print("Dickson's conjecture implies infinitely many such H2 primes.")
