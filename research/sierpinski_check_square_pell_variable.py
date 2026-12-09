"""Check Pell witnesses and the local conditions for fixed-norm progressions."""

from itertools import product
from math import gcd, lcm, prod

from sierpinski_check_adaptive42 import divisors, prime_verifier, quotient_specs
from sierpinski_check_global345 import mod23_and_lifts
from sierpinski_check_global4830 import GAP19, certificates_from_lean, new_rows
from sierpinski_check_pair_support import BASE, load_covers
from sierpinski_check_square_pell import HEAD_PERIOD, pell_factors, split, split_from_norm


# Complete predecessor factorizations with Lucas bases.
CERTIFICATES = {
    7045037: (2, (2, 2, 307, 5737)),
    1185671: (7, (2, 5, 139, 853)),
    9485369: (3, (2, 2, 2, 1185671)),
    142736333: (2, (2, 2, 199, 179317)),
    214777441: (23, (2, 2, 2, 2, 2, 3, 3, 3, 5, 83, 599)),
    5668276241: (3, (2, 2, 2, 2, 5, 11, 41, 157103)),
    130403326717: (5, (2, 2, 3, 3, 13, 2843, 98009)),
    91282328701901: (2, (2, 2, 5, 5, 7, 130403326717)),
    223346458491157: (14, (2, 2, 3, 3, 3, 3, 7, 11, 13, 17, 23, 307, 5737)),
    248162731656841: (62, (2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 23, 307, 5737)),
    12419989: (2, (2, 2, 3, 7, 199, 743)),
    298079737: (10, (2, 2, 2, 3, 12419989)),
    1192318949: (2, (2, 2, 298079737)),
    46600321953995629: (2, (2, 2, 3, 7, 7, 13, 5113, 1192318949)),
    12005363: (2, (2, 29, 449, 461)),
    235665049629014711: (23, (2, 5, 43, 61, 748379, 12005363)),
    6349481: (3, (2, 2, 2, 5, 181, 877)),
    3031794753998211661: (2, (2, 2, 3, 5, 31, 281, 913571, 6349481)),
    18855509: (2, (2, 2, 7, 673411)),
    37711019: (2, (2, 18855509)),
    527954267: (2, (2, 7, 37711019)),
    5516066181617: (3, (2, 2, 2, 2, 653, 527954267)),
    6566104539949612121: (3, (2, 2, 2, 5, 29759, 5516066181617)),
    53056408224705440101: (11, (2, 2, 3, 5, 5, 7, 13, 17, 23, 31, 293, 599, 913571)),
    59423177211670092913: (5, (2, 2, 2, 2, 3, 7, 7, 13, 17, 23, 31, 293, 599, 913571)),
    60635895113949074401: (21, (2, 2, 2, 2, 2, 3, 5, 5, 13, 17, 23, 31, 293, 599, 913571)),
    63667689869646528121: (19, (2, 2, 2, 3, 3, 5, 7, 13, 17, 23, 31, 293, 599, 913571)),
    376894400570690647009: (22, (2, 2, 2, 2, 2, 3, 7, 13, 17, 23, 569, 1153, 2549, 65981)),
    565341600856035970513: (10, (2, 2, 2, 2, 3, 3, 7, 13, 17, 23, 569, 1153, 2549, 65981)),
    5088074407704323734609: (31, (2, 2, 2, 2, 3, 3, 3, 3, 7, 13, 17, 23, 569, 1153, 2549, 65981)),
    5276521607989669058113: (5, (2, 2, 2, 2, 2, 2, 3, 7, 7, 13, 17, 23, 569, 1153, 2549, 65981)),
    5653416008224103374081: (13, (2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 7, 23, 23, 569, 569, 2549, 2549)),
    5653416008560359705121: (71, (2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 23, 569, 1153, 2549, 65981)),
    213449058631: (3, (2, 3, 3, 3, 5, 1381, 572449)),
    9585570325000949: (2, (2, 2, 103, 109, 213449058631)),
    53334113288305280237: (2, (2, 2, 13, 107, 9585570325000949)),
    5326852094307758186442074158843215678937441: (94, (2, 2, 2, 2, 2, 3, 5, 7, 13, 17, 23, 53, 569, 1153, 2549, 65981, 53334113288305280237)),
    15830069: (2, (2, 2, 251, 15767)),
    17040041: (6, (2, 2, 2, 5, 43, 9907)),
    820939008941: (3, (2, 2, 5, 19, 61, 2473, 14321)),
    436210963730856907: (3, (2, 3, 4993, 8863, 39199, 41911)),
    666134968447664461: (6, (2, 2, 3, 3, 5, 41, 193, 613, 7069, 107927)),
    2331472392354580021: (2, (2, 2, 3, 3, 5, 7, 13, 17, 23, 41, 82267, 107927)),
    11191067483301984097: (5, (2, 2, 2, 2, 2, 3, 3, 3, 7, 13, 17, 23, 41, 82267, 107927)),
    12589950918714732109: (2, (2, 2, 3, 3, 3, 3, 3, 7, 13, 17, 23, 41, 82267, 107927)),
    13988834354127480121: (22, (2, 2, 2, 3, 3, 3, 5, 7, 13, 17, 23, 41, 82267, 107927)),
    23431547: (2, (2, 3389, 3457)),
    424767084017: (3, (2, 2, 2, 2, 11, 103, 23431547)),
    5946739176239: (11, (2, 7, 424767084017)),
    11893478352479: (11, (2, 5946739176239)),
    37018243: (3, (2, 3, 3, 3, 131, 5233)),
    2203073329: (11, (2, 2, 2, 2, 3, 2027, 22643)),
    2446617115192228411: (2, (2, 3, 5, 37018243, 2203073329)),
    1118193082225481635601538820348871880121: (
        44, (2, 2, 2, 3, 3, 3, 5, 7, 13, 17, 23, 11893478352479, 2446617115192228411),
    ),
    161646941: (2, (2, 2, 5, 7, 13, 88817)),
    2461649: (3, (2, 2, 2, 2, 7, 31, 709)),
    132929047: (3, (2, 3, 3, 3, 2461649)),
    113941461926521: (7, (2, 2, 2, 3, 3, 5, 2381, 132929047)),
    138077687275606115903009: (6, (2, 2, 2, 2, 2, 11, 13, 13, 13, 1567, 113941461926521)),
}
prove_prime = prime_verifier(CERTIFICATES)

P0 = 13988834354127480121
H0 = 110
U0 = 285486413683568329

# q, p, d, v, U, q factors, neutral quotient factorizations, failure divisors.
# Quotient indices are one-based in quotient_specs order.
EXAMPLES = (
    (7045037, 248162731656841, 5, 11, 109, (7045037,), {
        1: (7045037, 7045037), 4: (223346458491157,),
        12: (43781, 55021, 214777441, 5668276241),
    }, {2: 59, 3: 5, 5: 137, 6: 5, 7: 15227, 8: 97, 9: 29, 10: 8543, 11: 109}),
    (3568408325, 63667689869646528121, 13, 29, 129, (5, 5, 142736333), {
        1: (5, 5, 5, 5, 142736333, 142736333), 2: (1093, 46600321953995629),
        6: (59423177211670092913,), 7: (53056408224705440101,),
        8: (60635895113949074401,), 12: (697481, 91282328701901, 3031794753998211661),
    }, {3: 769, 4: 29, 5: 811, 9: 4003, 10: 34036243, 11: 29}),
    (33625633105, 5653416008560359705121, 5, 11, 299931880040271529, (5, 709, 9485369), {
        1: (5, 5, 709, 709, 9485369, 9485369), 3: (565341600856035970513,),
        4: (5088074407704323734609,), 5: (376894400570690647009,),
        6: (5276521607989669058113,), 7: (19991, 235665049629014711),
        11: (5326852094307758186442074158843215678937441,),
        12: (41, 6566104539949612121, 5653416008224103374081),
    }, {2: 4019, 8: 139, 9: 43, 10: 787}),
    (1672652645, P0, 5, 11, U0, (5, 2837, 117917), {
        1: (5, 5, 2837, 2837, 117917, 117917), 2: (11191067483301984097,),
        4: (12589950918714732109,), 9: (2331472392354580021,),
        12: (17040041, 820939008941, 666134968447664461),
    }, {3: 29, 5: 107, 6: 467, 7: 42409, 8: 8929, 10: 15830069, 11: 3583}),
)


def cubic(a):
    return 1 + a * (218 * (5 * a * a + 4) + 35 * a + 29) // 2


def check_crt():
    mods = (8, 9, 7, 13, 17, 29)
    period = prod(mods)
    assert period == 3230136
    assert prod(mods[1:5]) * 4 == HEAD_PERIOD
    allowed = []
    for m in mods:
        allowed.append(tuple(a for a in range(m)
                             if (cubic(a)**2 - 1) % m == 0
                             and (m not in (13, 29) or (a*a + 1) % m == 0)
                             and (m != 8 or a % 4 == 3)))
    assert allowed == [(3, 7), (0,), (0, 1, 3), (8,), (0, 8, 12), (17,)]
    seeds = []
    for residues in product(*allowed):
        a = sum(r * (period // m) * pow(period // m, -1, m)
                for r, m in zip(residues, mods)) % period
        if cubic(a) % 4 == 1 and cubic(a) % 21 == 1:
            seeds.append(a)
    assert sorted(seeds) == [567315, 2087379, 3037419]
    for seed in seeds:
        for a in (seed, seed + period):
            q, u, w = cubic(a), 5*a*a + 4, 7 + 218*a
            p, h, plus, _ = pell_factors(q, 13, 29)
            assert (q*q - 1) % HEAD_PERIOD == 0 and (a*a + 1) % 377 == 0
            assert q*q % 377 == 1 and a % 2 == q % 2 == 1
            assert 2*(q + 13) == w*u + 29*a
            assert 4*plus == u*(5*w*w*u + 290*a*w + 29**2)
            assert (p + u) % (5*h) == 0 and gcd(p, 5*h) == 1
            split(q, u, 13, 29)


def residue_tables():
    _, pairs = load_covers()
    assert sum(map(len, pairs.values())) == 872
    rows = [*new_rows()]
    mod23, lifts, _, _ = mod23_and_lifts()
    rows.extend(mod23 + lifts)
    for name, count in (("SierpinskiOddIndexCover", 10), ("SierpinskiOddThreePositive", 3),
                        ("SierpinskiOddSeven", 5)):
        rows.extend(certificates_from_lean(name, count))
    extra = {(row["period"], row["residue"]) for row in rows}
    extra.update((m, b) for m, b, _ in GAP19)
    assert len(extra) == 55

    # Reconstruct the finite predicates of Index4830Arithmetic and Index24150.
    base345 = {0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342}
    base4830 = {t for t in range(4830) if t % 345 in base345
                and t % 7 not in (3, 4, 5) and t % 14 != 1 and t % 805 != 317}
    base64 = {t for t in base4830 if t % 35 not in (23, 30)}
    survivors = {t for t in range(24150) if t % 4830 in base64
                 and t % 25 not in (8, 13, 18, 23)}
    assert (len(base4830), len(base64), len(survivors)) == (82, 64, 260)
    return pairs, extra, survivors


def check_further_residual(p):
    factors = (31, 436210963730856907)
    assert 30 * prod(factors) == 29 * p + 1
    for prime in factors:
        prove_prime(prime)
    allowed29 = {1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25}
    residues = {divisor % 29 for divisor in divisors(factors)}
    assert residues == {1, 2, 15} and residues <= allowed29
    assert (p + 29) % 430 == 100
    assert (p + 4) % 25 == 0 and p % 20884500 == 20049121 != 3341521
    print("  FurtherResidual: offset-29 tests pass, implication at 25 fails")


def check_examples(pairs, extra, survivors):
    for q, p, d, v, u, q_factors, neutral, failures in EXAMPLES:
        prove_prime(p)
        assert p == 5*q*q - 4 and p > 18001 and p % BASE == p % 180 == 1
        assert q > 1 and prod(q_factors) == q
        for prime in q_factors:
            prove_prime(prime)
            assert prime % 4 == 1

        assert neutral.keys().isdisjoint(failures) and neutral.keys() | failures.keys() == set(range(1, 13))
        for i, (numerator, denominator, modulus) in enumerate(quotient_specs(p), 1):
            n, rem = divmod(numerator, denominator)
            assert rem == 0
            if i in neutral:
                assert prod(neutral[i]) == n
                for prime in neutral[i]:
                    prove_prime(prime)
                    assert prime % modulus == 1
            else:
                witness = failures[i]
                assert witness > 1 and n % witness == 0 and witness % modulus != 1
                if p == P0:
                    prove_prime(witness)

        old_factors = (3, 7, *neutral[12])
        assert prod(old_factors) == p*p + 20
        prove_prime(3)
        prove_prime(7)
        residues = {z % 10 for z in divisors(old_factors)}
        assert residues == {1, 3, 7} and (-p) % 10 == 9 and (-p) % 10 not in residues
        _, h, plus, minus = pell_factors(q, d, v)
        assert gcd(p, 5*h) == 1 and (p + u) % (5*h) == 0
        assert (plus if q == 7045037 else minus) % u == 0
        denominators = split(q, u, d, v)

        t = (p - 1) // BASE
        active = {f: rows for f, rows in pairs.items() if t % f == 0}
        hits = sorted((f, m, b) for f, rows in active.items() for m, b in rows if (t // f) % m == b)
        extra_hits = sorted((m, b) for m, b in extra if t % m == b)
        if q == 7045037:
            assert {f: len(rows) for f, rows in active.items()} == {22: 27}
            assert hits == [(22, 5, 2), (22, 19, 7)] and t % 24150 == 13754
        elif p == P0:
            assert t == 50236423019922 and t % 24150 == 19872
            assert {f: len(rows) for f, rows in active.items()} == {6: 74}
            assert not hits and extra_hits == [(86, 2)]
            assert u * 685452887450245518429 == plus * minus
        else:
            assert not active and not hits and t % 24150 == 4922
        assert (t % 24150 in survivors) == (p == P0)
        assert bool(extra_hits) == (p == P0)
        print(f"p={p}, t={t}, H={h}, U={u}, pair hits={hits}, neutral={len(neutral)}/12")
        print(f"  t mod 24150={t % 24150}, extra progression hits={extra_hits}")
        print(f"  Old quotient prime factors {neutral[12]}, failed quotient divisors {failures}")
        print(f"  Denominators {denominators}")
        if p == P0:
            check_further_residual(p)


def check_fixed_progressions(pairs, extra, survivors):
    pair_rows = [(d * m, d * b) for d, rows in pairs.items() for m, b in rows]
    pair_period = lcm(*(period for period, _ in pair_rows))
    extra_period = lcm(*(period for period, _ in extra))
    assert (pair_period, extra_period) == (186303745320, 50352363600)
    index_period = lcm(pair_period, extra_period, 24150)
    assert index_period == 1863037453200

    scale = 125
    e = lcm(BASE * index_period, U0, 5 * H0, 5 * scale)
    assert e == 740525220016875255355993368208440000
    assert e % (20 * scale) == e % 20884500 == 0
    assert P0 % (5 * H0) == (-U0) % (5 * H0) == 21
    assert (P0**2 + 5 * H0**2) % U0 == 0

    # Changing just the index coordinate at 43 also avoids the extra row.
    adjusted = P0 + e // 43
    assert adjusted == 17221516744578508299438851062560121
    assert (adjusted - P0) % lcm(U0, 5 * H0, 5 * scale, 20884500) == 0
    for seed, mod43, expected_extra in ((P0, 2, {(86, 2)}), (adjusted, 10, set())):
        t, rem = divmod(seed - 1, BASE)
        assert rem == 0 and t % 24150 == 19872 and 19872 in survivors
        assert t % 43 == mod43
        assert all(t % period != residue for period, residue in pair_rows)
        assert {(m, b) for m, b in extra if t % m == b} == expected_extra

        b0, rem = divmod(seed + 4, scale)
        assert rem == 0 and gcd(seed, e) == gcd(b0, e) == 1 and b0 % 4 == 1
        # Every prime of e divides e/scale since e contains 5**4.
        assert (seed + 4) % (5 * scale) == scale
        split_from_norm(seed, U0, H0)
        print(f"  Fixed-norm progression p = {seed} mod {e}, b0 = {b0}")

    p = P0 + 1510 * e
    assert p == 1118193082225481635601538820348871880121
    prove_prime(p)
    factors = (457, 877, 161646941, 138077687275606115903009)
    assert scale * prod(factors) == p + 4 and len(set(factors)) == len(factors)
    for factor in factors:
        prove_prime(factor)
        assert factor % 4 == 1
    split_from_norm(p, U0, H0)
    assert p % 89 == 43
    split_from_norm(p, 89, 2)
    print(f"  Certified nonsquare-head H2 prime {p} splits at H=110 and H=2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_crt()
    tables = residue_tables()
    check_examples(*tables)
    check_fixed_progressions(*tables)
