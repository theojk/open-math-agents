#!/usr/bin/env python3
"""Reproduce the complete source censuses and verify the prime-child examples."""

import argparse
from collections import Counter
from math import gcd, isqrt, lcm, prod
from typing import Iterator, NamedTuple


class Witness(NamedTuple):
    kind: str
    a: int
    b: int
    k: int
    w: int

    @property
    def modulus(self) -> int:
        return 5 * self.a * self.b

    def numerator(self, p: int, kind: str) -> int:
        return p * self.k + 1 if kind == "I" else p + self.k

    def reduced_modulus(self, source: int) -> int:
        return self.modulus // gcd(self.modulus, source - 1)


def type_i(source: int) -> Iterator[Witness]:
    lower = source // 5
    upper = 2 * (source + 1) // 5
    # Enumerate a | v and h | v/a by visiting the multiples v of each a*h.
    for a in range(1, upper + 1):
        for h in range(1, upper // a + 1):
            ah = a * h
            numerator = source * a + h
            first = (lower // ah + 1) * ah
            for v in range(first, upper + 1, ah):
                denominator = 5 * v - source
                if numerator % denominator == 0:
                    b = numerator // denominator
                    if b >= a and (a + b) % h == 0:
                        yield Witness("I", a, b, (a + b) // h, v // ah)


def type_ii(source: int) -> Iterator[Witness]:
    a = 1
    while (5 * a - 2) * a <= source:
        for b in range(a, source // (5 * a - 2) + 1):
            modulus = 5 * a * b
            k = -source % modulus
            if k > 0 and (a + b) % k == 0:
                yield Witness("II", a, b, k, (source + k) // modulus)
        a += 1


def is_prime(n: int) -> bool:
    if n == 2:
        return True
    return n > 2 and n % 2 != 0 and all(n % d for d in range(3, isqrt(n) + 1, 2))


def prime_factors(n: int) -> tuple[int, ...]:
    factors = []
    for d in range(2, isqrt(n) + 1):
        if d * d > n:
            break
        while n % d == 0:
            factors.append(d)
            n //= d
    if n > 1:
        factors.append(n)
    return tuple(factors)


def check_split(p: int, witness: Witness) -> tuple[int, int, int]:
    kind, a, b, k, w = witness
    assert 0 < a <= b and k > 0 and w > 0 and (a + b) % k == 0
    assert witness.modulus * w == witness.numerator(p, kind)
    h = (a + b) // k
    if kind == "I":
        x, y, z = p * w * a * b, w * h * a, w * h * b
    else:
        x, y, z = w * a * b, p * w * h * a, p * w * h * b
    assert 5 * x * y * z == p * (x * y + x * z + y * z)
    return x, y, z


def census(source: int, show_witnesses: bool) -> tuple[list[Witness], set[int]]:
    assert source > 5 and is_prime(source)
    witnesses = sorted([*type_i(source), *type_ii(source)])
    typed = {(kind, a, b, k) for kind, a, b, k, _ in witnesses}
    triples = {(a, b, k) for _, a, b, k, _ in witnesses}
    moduli = {w.reduced_modulus(source) for w in witnesses}
    counts = Counter(w.kind for w in witnesses)
    assert len(typed) == len(witnesses)
    for witness in witnesses:
        check_split(source, witness)
        assert gcd(witness.k, witness.modulus) == gcd(source, witness.modulus) == 1
        assert witness.reduced_modulus(source) > 2
        if show_witnesses:
            print(witness, "D =", witness.reduced_modulus(source))
    print(f"p0={source}  I={counts['I']}  II={counts['II']}  "
          f"distinct triples={len(triples)}  distinct D={len(moduli)}", flush=True)
    return witnesses, moduli


class Child(NamedTuple):
    q: int
    p: int
    same: int
    flip: int
    head: tuple[int, ...]
    unit_class: bool

    @property
    def h2(self) -> bool:
        return len(self.head) > 1 and all(r % 4 == 1 for r in self.head)


def prime_children(source: int, witnesses: list[Witness], modulus: int,
                   limit: int) -> Iterator[Child]:
    for q in range(2, limit + 1):
        p = 1 + q * (source - 1)
        if not is_prime(q) or not is_prime(p):
            continue
        same_count = flip_count = 0
        for witness in witnesses:
            opposite = "II" if witness.kind == "I" else "I"
            same = witness.numerator(p, witness.kind) % witness.modulus == 0
            flip = witness.numerator(p, opposite) % witness.modulus == 0
            d = witness.reduced_modulus(source)
            assert same == ((q - 1) % d == 0)
            assert flip == ((q * source + 1) % d == 0)
            same_count += same
            flip_count += flip
        assert (p + 4) % 5 == 0
        head = (p + 4) // 5
        factors = prime_factors(head)
        assert prod(factors) == head and all(is_prime(r) for r in factors)
        yield Child(q, p, same_count, flip_count, factors, gcd(q * p, modulus) == 1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print all typed source witnesses")
    args = parser.parse_args()

    small, small_moduli = census(11, args.list)
    assert small == [Witness("I", 1, 3, 4, 3), Witness("I", 4, 5, 9, 1),
                     Witness("II", 1, 3, 4, 1)]
    assert small_moduli == {3, 10}
    assert list(prime_children(11, small, lcm(*small_moduli), 3)) == [
        Child(3, 31, 0, 0, (7,), False)
    ]

    source = 1 + 278460 * 6
    large, moduli = census(source, args.list)
    assert Counter(w.kind for w in large) == {"I": 199, "II": 68}
    assert len({(a, b, k) for _, a, b, k, _ in large}) == 263
    assert len(moduli) == 211

    modulus = lcm(*moduli)
    children = list(prime_children(source, large, modulus, 307))
    assert [(c.q, c.p, c.same, c.flip, c.head) for c in children if c.q <= 67] == [
        (5, 8353801, 0, 1, (1670761,)),
        (13, 21719881, 0, 0, (11, 109, 3623)),
        (19, 31744441, 0, 3, (6348889,)),
        (37, 61818121, 0, 1, (5, 5, 5, 98909)),
        (43, 71842681, 0, 1, (23, 457, 1367)),
        (67, 111940921, 0, 0, (5, 229, 19553)),
    ]
    rescue = Witness("I", 1, 69, 14, 67799)
    assert rescue in large and rescue.reduced_modulus(source) == 23
    assert rescue.numerator(61818121, "II") % rescue.modulus == 0
    misses = [c for c in children if c.same == c.flip == 0]
    assert misses[0].q == 13
    assert next(c for c in misses if c.h2).q == 67
    assert next(c for c in misses if c.h2 and c.unit_class) == Child(
        307, 512923321, 0, 0, (5, 41, 500413), True
    )
    assert all((source - 1) % d != 0 for d in moduli)
    assert gcd(source - 2, modulus) == gcd((source - 1) // 5 - 1, modulus) == 1

    for c in children:
        if c.q <= 67 or c.q == 307:
            print(c, "H2 =", c.h2)
    for p, witness in (
        (31, Witness("II", 1, 7, 4, 1)),
        (21719881, Witness("II", 455, 1364, 1819, 7)),
        (111940921, Witness("II", 251, 14868, 15119, 6)),
        (512923321, Witness("II", 4667, 21982, 26649, 1)),
    ):
        print(f"Split at p={p}: {check_split(p, witness)}")


if __name__ == "__main__":
    main()
