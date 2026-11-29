#!/usr/bin/env python3
"""Verify the Type I extension of the 37/29 cover for d = 437."""

from math import lcm


B = 278460 * 437
PARENT_MODULUS = 106581090
PARENT_RESIDUES = (24120889, 77368699)

# (modulus, residue, r, f, fixed parameter, its value)
ROWS = (
    (44, 1, 88, 259, "w", 2),
    (24, 19, 1, 224, "h", 27),
    (1624, 23, 22736, 139, "w", 2),
    (516, 175, 3096, 1598219, "w", 78),
)


def exact_div(numerator, denominator):
    quotient, remainder = divmod(numerator, denominator)
    if remainder:
        raise ValueError(f"{denominator} does not divide {numerator}")
    return quotient


def check_row(modulus, residue, r, f, fixed, value):
    if not 0 < residue < modulus or min(r, f, value) <= 0 or fixed not in ("h", "w"):
        raise ValueError(f"Invalid row for R = {residue} mod {modulus}")

    p0, p1 = 1 + B * residue, B * modulus
    # Each pair contains the constant term and slope in R = residue + modulus*n.
    other = (exact_div(p0 + f, 5 * r * value), exact_div(p1, 5 * r * value))
    h, w = ((value, 0), other) if fixed == "h" else (other, (value, 0))
    k = (exact_div(5 * r * r * w[0] + 1, f), exact_div(5 * r * r * w[1], f))
    if any(a <= 0 or b < 0 for a, b in (h, w, k)) or h[0] * k[0] <= r:
        raise ValueError(f"Nonpositive parameter for R = {residue} mod {modulus}")

    # Directly clear denominators. The degrees of x, y, z are at most 1, 3, 4
    # because one of h and w is constant and s = kh - r has degree at most 2.
    # Nine distinct evaluations prove the degree-at-most-eight identity.
    for n in range(9):
        p = p0 + p1 * n
        hn, wn, kn = (a + b * n for a, b in (h, w, k))
        s = kn * hn - r
        x, y, z = wn * hn * r, wn * hn * s, p * wn * r * s
        if 5 * x * y * z != p * (x * y + x * z + y * z):
            raise ValueError(f"Invalid identity for R = {residue} mod {modulus}")


def main():
    for row in ROWS:
        check_row(*row)

    period = lcm(PARENT_MODULUS, *(row[0] for row in ROWS))
    if period != 4 * PARENT_MODULUS:
        raise ValueError(f"Unexpected joint period {period}")

    for parent in PARENT_RESIDUES:
        for residue in range(parent, period, PARENT_MODULUS):
            matches = [i for i, (modulus, a, *_) in enumerate(ROWS, 1)
                       if residue % modulus == a]
            if not matches:
                raise ValueError(f"Uncovered residue {residue} mod {period}")
            print(f"R = {residue} mod {period}: rows {', '.join(map(str, matches))}")
    print(f"Verified {len(ROWS)} identities and all 8 lifts")


if __name__ == "__main__":
    main()
