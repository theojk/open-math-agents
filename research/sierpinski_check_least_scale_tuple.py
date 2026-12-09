"""Verify one admissible Schinzel tuple with prescribed least scale 19."""

from math import gcd, isqrt, lcm


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    h0 = 19
    offsets = (4, 9, 14, 19, 24, 29, 34, 39, 44)
    mod = lcm(278460 * 1863037453200, 180, 25, 430, 5*h0,
              *(k*(k+1) for k in offsets), 5*6, 5*21)
    # Each row describes (A*p^2+B*p+C)/denom and a forced residue 1 mod m.
    forms = [(0, 1, 0, 1, 1)]
    for k in offsets:
        if k != 4:
            forms.append((0, 1, k, k+1, k))
        forms.append((0, k, 1, k+1, k))
    for k in (5, 20):
        forms += [(0, 1, k, k+1, 5), (0, k, 1, k+1, 5)]
    for h in range(1, h0):
        c = 1+5*h*h
        mod = lcm(mod, 5*h*c)
        forms.append((1, 0, 5*h*h, c, 5*h))

    def numerator(row, x):
        A, B, C, _, _ = row
        return A*x*x+B*x+C

    for u in range(9, 1_000_000, 20):
        if u % (5*h0) != 5*h0-1 or not prime(u) or mod % u == 0:
            continue
        roots = [v for v in range(1, u) if (v*v+5*h0*h0) % u == 0]
        if len(roots) == 2 and all((v+4) % u and
                                   all(numerator(f,v) % u for f in forms) for v in roots):
            break
    else:
        raise ValueError("Auxiliary norm prime missing")
    for a in range(5, 1_000_000, 4):
        if prime(a) and mod*u % a and all(numerator(f,-4) % a for f in forms):
            break
    else:
        raise ValueError("Auxiliary head prime missing")
    na = -5*pow(mod,-1,a) % a
    nu = (roots[0]-1)*pow(mod,-1,u) % u
    n0 = na+a*((nu-na)*pow(a,-1,u) % u)
    p0, step = 1+mod*n0, mod*a*u
    require((p0+4) % a == 0 and p0 % u == roots[0], "Wrong CRT class")
    require((p0-1) % (278460*1863037453200) == step % (278460*1863037453200) == 0,
            "Wrong zero-index class")

    polynomials = set()
    for A, B, C, den, m in [*forms, (0, 1, 4, 5*a, 4)]:
        nums = (A*step*step, (2*A*p0+B)*step, A*p0*p0+B*p0+C)
        require(all(v % den == 0 for v in nums), "Nonintegral coefficient")
        a2, a1, a0 = coeff = tuple(v//den for v in nums)
        require(a1 > 0 and a0 > 0 and (a2 == 0 or a1*a1 < 4*a2*a0), "Reducible shape")
        require(gcd(*coeff) == 1, "Nonprimitive polynomial")
        require(a2 % m == a1 % m == (a0-1) % m == 0, "Residue not identically one")
        polynomials.add(coeff)
    degree = sum(2 if a2 else 1 for a2, _, _ in polynomials)
    for q in range(2, degree + 1):
        if prime(q):
            require(any(all((a2*t*t+a1*t+a0) % q for a2,a1,a0 in polynomials) for t in range(q)),
                    f"Fixed prime divisor {q}")
    # Larger primes cannot divide every product value: degree < q and primitivity
    # ensures the reduced product is a nonzero polynomial over the field.
    for t in (0, 1, 2, 83):
        p = p0+step*t
        v, rem = divmod(p*p+5*h0*h0, u)
        r, rr = divmod(p+u, 5*h0)
        s, sr = divmod(p+v, 5*h0)
        require(rem == rr == sr == 0 and min(r,s) > 0 and 5*h0*r*s == p*(r+s)+h0,
                "Incorrect displayed scale-19 witness")
    print(f"Certified {len(polynomials)} primitive irreducible forms, total degree {degree}, "
          f"no fixed prime divisor; a={a}, u={u}, rho={roots[0]}.")
    print("Simultaneous primality is exactly the conditional step.")


if __name__ == "__main__":
    main()
