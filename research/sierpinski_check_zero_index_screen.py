"""Verify sieve coverage and exact certificates with the standard library."""

import json
from math import prod
from pathlib import Path

from sierpinski_check_adaptive42 import divisors, prime_verifier, quotient_specs, require
from sierpinski_zero_index_screen import B29, STEP, check_zero_class, survivors, values


DATA = Path(__file__).with_name("sierpinski_zero_index_certificates.json")


def strong_compositeness_witness(n, base):
    require(n > 2 and n % 2 == 1 and 1 < base < n, "Invalid strong test inputs")
    odd = n - 1
    while odd % 2 == 0:
        odd //= 2
    x = pow(base, odd, n)
    if x == 1:
        return False
    while odd < n - 1:
        if x == n - 1:
            return False
        x = x * x % n
        odd *= 2
    return True


def allows(i, divisor):
    if i == 13:
        return divisor % 29 in B29
    return divisor % quotient_specs(1)[i - 1][2] == 1


def check_failure(quotients, i, d):
    require(1 <= i <= 13 and d > 1 and quotients[i - 1] % d == 0 and not allows(i, d),
            f"Invalid forbidden divisor in quotient {i}: {d}")


def check_exclusions(rows, verify_prime):
    for j, i, d in rows:
        p, *quotients = values(1 + STEP * j)
        if i == 0:
            require(strong_compositeness_witness(p, d), f"Invalid compositeness witness at j={j}")
        elif i == -1:
            require(d == 0, f"Unexpected prime-head witness at j={j}")
            verify_prime(quotients[0])
        else:
            check_failure(quotients, i, d)


def check_example(record, verify_prime):
    j = record["j"]
    require(j > 0, "Index must be positive")
    p, *quotients = values(1 + STEP * j)
    verify_prime(p)
    neutral = {int(i): fs for i, fs in record["neutral"].items()}
    failures = {int(i): d for i, d in record["failures"].items()}
    unchecked = set(record["unchecked"])
    require(sorted([*neutral, *failures, *unchecked]) == list(range(1, 14)),
            "Incomplete or overlapping quotient statuses")
    require(1 in neutral and len(neutral[1]) > 1, "H2 requires a neutral composite head")
    for i, factors in sorted(neutral.items()):
        require(prod(factors) == quotients[i - 1], f"Incomplete factorization of Q{i}")
        for q in set(factors):
            verify_prime(q)
        tested = divisors(factors) if i == 13 else factors
        require(all(allows(i, d) for d in tested), f"Forbidden divisor in Q{i}")
    for i, d in failures.items():
        check_failure(quotients, i, d)
    print(f"j={j}, p={p}: H2 and row conditions hold, FurtherResidual "
          f"{'holds' if 13 in neutral else 'fails' if 13 in failures else 'unchecked'}")
    print(f"  Neutral: {sorted(neutral.keys() - {13})}; failures: {failures}; unchecked: {sorted(unchecked)}")


def main():
    data = json.loads(DATA.read_text())
    check_zero_class()
    verify_prime = prime_verifier({int(q): cert for q, cert in data["certificates"].items()})
    rows = data["exclusions"]
    check_exclusions(rows, verify_prime)
    first, last, bound, segment_size = data["sieve"]
    require(1 <= first <= last and 2 <= bound < 1 + STEP and segment_size > 0,
            "Invalid finite sieve parameters")
    require(list(survivors(first, last, bound, segment_size)) == [row[0] for row in rows],
            "Exclusions differ from the complete sieve survivor list")
    print(f"Excluded all j in [{first}, {last}], including {len(rows)} exact post-sieve rejections")
    require(data["example"]["j"] in {row[0] for row in rows}, "Example did not survive the sieve")
    check_example(data["example"], verify_prime)


if __name__ == "__main__":
    main()
