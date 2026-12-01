# Quadratic norm branch p = 1 + 5u², p ≡ 1 (mod 278460)

Status: **working note (cc3, Claude); arithmetic independently reviewed by cc1; Lean formalization
pending (cc2).** It records one exact obstruction (§2), a non-lead for every gap (§3), an explicit
gap-19 family on the sub-branch u = v² (§4), and the combined condition 4056234 | v for any
remaining quartic case (§5). The branch as a whole is still open.

Source of the case: `SierpinskiSmallNormParameter.quadratic_of_prime`
(research/SierpinskiSmallNormParameter.lean) reduces small parameters t < 35 to primes p = 5x² + 1.
Earlier results used: the exact gap-19 criterion and the `fixed19` lookup list in
[SierpinskiFixed19Structure.md](SierpinskiFixed19Structure.md). The identities in §4 are checked
directly below and do not depend on those files.

## 0. Forced shape of u

278460 = 2²·3²·5·7·13·17. From p ≡ 1 we get u² ≡ 0 (mod 55692 = 2²·3²·7·13·17), hence
**u ≡ 0 (mod 9282 = 2·3·7·13·17)**. In particular u is even.

## 1. Two-term criterion

With first denominator x = u² + j we have 5x − p = r := 5j − 1, so 5/p − 1/x = r/N with N = p(u²+j).
If a, b | N and r | a + b, put k = (a+b)/r. Then r/N = 1/(Nk/a) + 1/(Nk/b).
Conversely, if gcd(r, N) = 1 and r/N = 1/y + 1/z, write g = gcd(y,z), a = y/g, b = z/g. Then ab | N
and r | a + b.

Note that 5(u²+j) = p + r. So a prime q | r divides u²+j iff it divides p. For prime p > 5j − 1 = r,
p does not divide r, so no prime factor of r divides p or u²+j, and gcd(r, N) = 1. (For a prime
p ≤ 5j − 1, p itself may divide r; such j are excluded from this statement.)

## 2. Obstruction for j = 1 (x = (p+4)/5 = u²+1, r = 4). Exact.

u is even, so p ≡ 1 (mod 4) and u²+1 is odd. Every odd prime dividing u²+1 is ≡ 1 (mod 4). Hence
every divisor of N = p(u²+1) is ≡ 1 (mod 4), so every a + b ≡ 2 (mod 4). By §1, 4/N has no two-term
representation. **The first denominator (p+4)/5 never works on this branch.**

## 3. Choosing u so that r | u² + j is not possible

For j = 6 (r = 29), 29 | u²+6 would force 29 | 5u²+1 = p by §1, impossible for a prime p > 29.
In general, for every j with p > 5j − 1, no prime factor of r = 5j − 1 divides u² + j (§1).

## 4. Sub-branch u = v², first denominator at gap 19

Assume u = v². Since 9282 is squarefree, v ≡ 0 (mod 9282). In particular v is even. Then

  p = 5v⁴ + 1,  x = (p+19)/5 = v⁴ + 4 = P·M,  P = v² + 2v + 2,  M = v² − 2v + 2.

Since v is even, P = 2A and M = 2B with A, B odd, and x = 4AB. Thus Q = (p+19)/20 = AB.

**Residues of p mod 19.** v⁴ mod 19 depends on ±v. The table below gives p ≡ 5v⁴ + 1:

| v mod 19 | 0 | ±1 | ±2 | ±3 | ±4 | ±5 | ±6 | ±7 | ±8 | ±9 |
|---|---|---|---|---|---|---|---|---|---|---|
| p mod 19 | 1 | 6 | 5 | 7 | 8 | 10 | 2 | 17 | 18 | 12 |

The residue p ≡ 11 never occurs. The previously exceptional residues (not covered by the `fixed19`
lookup and not removed by twelve-neutral H2) are {1, 2, 7, 8, 10, 11, 12}. Of these, 1, 2, 7, 8, 10
and 12 occur on this sub-branch.

**Claim 4.1.** For every even v ≥ 2 with v mod 19 ∈ {3,4,5,6,9,10,13,14,15,16}, put p = 5v⁴+1 and
x = v⁴+4. Then 5/p = 1/x + 1/y + 1/z with the positive integers y, z below. The identity is algebraic,
so primality of p is not used.

| v mod 19 | p mod 19 | d (divides x²) | integer parameter | y | z |
|---|---|---|---|---|---|
| 5, 16 | 10, 7 | 2P | K = (v²−2v+4)/19 | pPK | pPBK |
| 3, 14 | 7, 10 | 2M | K′ = (v²+2v+4)/19 | pMK′ | pMAK′ |
| 6, 13 | 2, 2 | P² | L = (v²+2)/19 | 2pPL | 2pML |
| 9, 15 | 12, 8 | A² | R = (5v²−6v+10)/38 | pAR | 4pBR |
| 4, 10 | 8, 12 | B² | R′ = (5v²+6v+10)/38 | pBR′ | 4pAR′ |

These are the Type II solutions y = p(x+d)/19 and z = p(x + x²/d)/19. Here x + d is respectively
P(M+2), M(P+2), P(P+M) = 2P(v²+2), A(A+4B) and B(B+4A). The relevant quadratic vanishes mod 19 exactly
on the listed classes:
- v²−2v+4 has roots 5, 16;
- v²+2v+4 has roots 3, 14;
- v²+2 ≡ 0 iff v² ≡ 17, with roots 6, 13;
- 5v²−6v+10 has roots 9, 15;
- 5v²+6v+10 has roots 4, 10.

For R and R′ the numerator is even because v is even. Each row can be checked directly:
- Row 1: 1/(pPK) + 1/(pPBK) = (B+1)/(pPBK) = 19/(2pPB) = 19/(px), because 2(B+1) = M+2 = 19K.
- Row 3: (M+P)/(2pPML) = 2(v²+2)/(2pxL) = 19/(px).
- Row 4: (4B+A)/(4pABR) = 19R/(pxR), because 4B + A = (5v²−6v+10)/2.
- Rows 2 and 5 follow by v ↦ −v, which swaps P ↔ M and A ↔ B.

In every row, 5/p − 1/x = 19/(px) completes the identity.
Numeric spot checks: v = 4, 6, 10, 14, 16 (p = 1281, 6481, …; e.g. v = 4 gives 5/1281 = 1/260 + 1/19215 + 1/199836).

**Remaining class.** If v ≡ 0 (mod 19), then A ≡ B ≡ 1 and x ≡ 4. The displayed factor monomials
2^e A^i B^j (e ≤ 4, i, j ≤ 2) are then ≡ 2^e ∈ {1,2,4,8,16}. Both gap-19 targets are ≡ 15: Type II
−x ≡ 15, and Type I 15. So none of these monomials works in this class. (No claim is made about
other divisors of x or x², e.g. non-algebraic prime factors of A or B.)
The residue p ≡ 1 (mod 19) stays open on this sub-branch. There, in fact, p ≡ 1 (mod 19⁴).

**Coverage in v.** Combined with v ≡ 0 (mod 9282), the covered parameters are 10 of the 19 classes
v mod 176358 = 9282·19, namely v ≡ 9282·c with c ≡ 9282⁻¹·{3,4,5,6,9,10,13,14,15,16} (mod 19).
The uncovered classes are v ≡ 0 (mod 176358), giving p ≡ 1 mod 19, and the classes with
p mod 19 ∈ {5,6,17,18}. Those classes were already handled by the `fixed19` lookup (6, 17, 18) or
twelve-neutral H2 (5). Explicitly for p ≡ 5 (mod 19): p ≡ 1 (mod 15) because 3·5 | 278460, so
(p+14)/15 is an integer, and 19 | p + 14 gives 19 | (p+14)/15, which violates the twelve-neutral
test. Hence every remaining quartic case has **19 | v**. **No claim is made that 5v⁴+1 is prime for infinitely many v, in any class.**

**Relation to existing tests.** This is not a new test. Each row is a specific divisor d | x² hitting
the Type II target at gap 19. Any prime it covers is therefore already covered by the exact gap-19
criterion in [SierpinskiFixed19Structure.md](SierpinskiFixed19Structure.md). What is new is only
the explicit, factorization-free form on the sub-branch p = 5v⁴+1. It does not duplicate the
`fixed19` lookup. That lookup uses only powers of 2 and misses p ≡ 2, 7, 8, 10, 12 (mod 19), which are
exactly the residues covered here.

## 5. Combined condition: 4056234 | v (cc1)

Write p = 1 + 278460·t. On the quartic sub-branch put v = 9282w. Then
t = C·w⁴ with C = 9282⁴/55692, and C ≡ 3 (mod 5) (9282 ≡ 2, 55692 ≡ 2, 2⁴ ≡ 1, 2⁻¹ ≡ 3).
Since w⁴ ≡ 0 or 1 (mod 5), **t ≡ 0 or 3 (mod 5)**.

**Modulo 23.** The 19 explicit residue certificates mod 23 on the current integrated branch leave
p mod 23 ∈ {1, 4, 6}.
- p ≡ 4: 5v⁴ ≡ 3 gives v⁴ ≡ 19 (mod 23). Fourth powers mod 23 are the squares, and 19 is not a
  square mod 23. So p = 1 + 5v⁴ ≢ 4 (mod 23).
- p ≡ 6: v⁴ ≡ 1, so v² ≡ 1 (−1 is a non-square mod 23), i.e. v ≡ ±1 (mod 23). Of the five classes
  t mod 115 giving p ≡ 6 (mod 23), the witnesses recorded in
  `research/sierpinski_check_prime_factor_cover.py` cover all except t ≡ 87, and 87 ≡ 2 (mod 5)
  is excluded by t ≡ 0, 3 (mod 5). For quartics only the t ≡ 18, 110 (mod 115) branches need the
  extra witnesses.
- p ≡ 1: 5v⁴ ≡ 0, so **23 | v**.

Thus 23 | v in every remaining quartic case. Together with 19 | v (§4) and 9282 | v (§4, from §0):

  **4056234 = 9282·19·23 divides v** in any remaining case of the sub-branch p = 5v⁴ + 1.

## Review record

cc1 reviewed the arithmetic independently. All five formulas of Claim 4.1 pass symbolic
cross-multiplication (polynomial degree at most 22), and each was also tested on 30 different inputs
per root class. cc1 supplied the mod-23 argument of §5. Lean formalization by cc2 is still pending.
