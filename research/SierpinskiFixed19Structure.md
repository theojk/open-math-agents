# Exact prime-factor criterion at gap 19

Let $p$ be prime with $p\equiv1\pmod{278460}$, and put
$Q=(p+19)/20$ and $x=4Q$. Then $Q\equiv p\pmod{19}$ and $19\nmid Q$.
The fixed-denominator equivalence reduces a split beginning with $1/x$
to finding $d\mid x^2$ with $d\equiv-x$ (Type II) or
$d\equiv15$ (Type I) modulo $19$. The latter is $5d+1\equiv0$.
[FixedDenominator](SierpinskiFixedDenominator.lean)

For a prime $q\mid Q$, let $j(q)\in[-8,9]$ be its signed base-two
logarithm modulo $19$. Define the weights with multiplicities by

$$B=\sum_{q\mid Q}v_q(Q)\max(j(q),0),\qquad
N=\sum_{q\mid Q}v_q(Q)\max(-j(q),0).$$

**The split at gap 19 fails if and only if at least one of these holds.**

1. $B\le3$ and $N\le3$. The only prime residues that can occur are
   $1,2,4,8,10,5,12$, with weights $0,+1,+2,+3,-1,-2,-3$ respectively.
   At most six factors counted with multiplicity differ from $1$ modulo $19$.
   Each copy of the actual prime $2$ in $Q$ costs one unit of $B$.
2. $Q$ is odd and every prime factor has residue in the order-three subgroup
   $\{1,7,11\}$. The exponents in this subgroup may be arbitrarily large.

The cases can be made disjoint by requiring a factor of residue $7$ or
$11$ in case 2.

## Proof

The powers of $2$ exhaust the nonzero residues modulo $19$. The logs of
$-1$ and $15$ are $9$ and $11$. Put $a=v_2(x)=2+v_2(Q)$ and center the
divisor logarithms at $\log_2 x\equiv 2+B-N$. Each of the $a$ occurrences
of $2$ contributes a centered exponent in $\{-1,0,1\}$. Each occurrence
of an odd prime $q\mid Q$ contributes $-j(q),0,j(q)$. Repeated copies of a
prime give exactly the exponent range from $-v_q(Q)$ to $v_q(Q)$ at that
prime, so the choices yield all the square-divisor residues. Type II asks
for centered log $9$.

If Type II fails, $a\le8$. A single odd-prime occurrence of magnitude
$s=|j(q)|\ge9-a$ would reach $9$ with the interval $[-a,a]$.
Consequently every $s\le8-a$. For $a=2$, an occurrence of magnitude six
with any occurrence of magnitude $s\in\{1,\ldots,5\}$ would yield
$6+s\in[7,11]$ and reach $9$. When magnitude six occurs and all other
magnitudes are zero or six, the centered log set modulo 18 is
$\{0,6,12\}+[-2,2]$. Its missing logs are $3,9,15$. Since
$\log_2 x\equiv2\pmod6$, the uncentered missing logs are precisely the
class $5\pmod6$, which contains both targets. This gives case 2 with a
factor of residue $7$ or $11$.

In all other cases compatible with Type II failure, $s\le2a+1$ for each
odd-prime occurrence. Starting at $[-a,a]$, adding $\{-s,0,s\}$ to
$[-R,R]$ gives $[-R-s,R+s]$ whenever $s\le2R+1$, since the three
integer intervals overlap or abut. Thus the final centered interval before
reduction modulo 18 is $[-W,W]$, where $W=2+B+N$. It misses log $9$
exactly when $W\le8$. The uncentered interval is $[-2N,4+2B]$.
The nearest representatives of the Type I target on either side of zero
are $-7$ and $11$, so Type I also fails exactly when $N\le3$ and $B\le3$.
Conversely, these budgets give $W\le8$ and every odd-prime magnitude at
most three, so the interval argument applies and both targets fail.
If $Q$ is odd and all factors have residue $1$, both budgets are zero.

The proof gives a way to recover a divisor. In the interval case,
choose the target in the full interval and go backwards through the three
translates at each addition. In the other success cases the forced powers
of two and at most two odd-prime occurrences give the Type II target
directly. The checker independently closes the possible multiplicative
divisor-residue states under adding prime occurrences. It admits every
odd-prime residue including residue $2$, treats the actual power of two
separately, and checks all multiplicities via finite closure. The proof
covers $a\ge9$ directly from the forced powers of two.

## Intersection with the H2 filters

The actual lookup for `fixed19` misses
$\{1,2,4,5,7,8,10,11,12\}$ and `fixed29` misses
$\{1,2,4,5,6,7,8,11,15,18,21,22,25\}$. These lists come from the
forced factors $4$ and $6$, respectively. Both exact gap-19 failure
families give residues in the `fixed19` list. Twelve-neutral H2 removes
$p\equiv4,5\pmod{19}$. In those two classes, respectively,
$19\mid(14p+1)/15$ and $19\mid(p+14)/15$, but $19\not\equiv1\pmod7$.
Thus a counterexample must meet one of the exact gap-19 failure conditions,
have $p\bmod19\in\{1,2,7,8,10,11,12\}$ and $p\bmod29$ in the
displayed `fixed29` exception list, pass the twelve neutrality tests,
and avoid all 872 row covers.
[PivotResidues](SierpinskiPivotResidues.lean),
[TwelveQuotients](SierpinskiTwelveQuotients.lean),
[row audit](SierpinskiPairSupport.md)

### All index supports

For $p=1+278460t$, the checker exhausts the 1024 possible supports of
$t$ among $U=\{2,3,5,7,11,19,23,29,37,43\}$. The pair cofactor shortcuts
leave 781 supports to check. For each active pair $d$ it excludes the
translated classes $t\equiv da\pmod m$ from the rows, since $d\mid t$
and $\gcd(d,m)=1$. The CRT check uses moduli $16,25$ and the remaining
primes of $U$. It imposes both lookups and excludes a residue when a
prime in $U$ would divide $p$ or violate a quotient test. It also
excludes prime powers forced in $Q$ whose individual weights exceed
the budgets for that value of $p\bmod19$, or whose residues are outside
the subgroup in case 2. For case 1, if $j$ is the signed log of
$p\bmod19$, then $B-N=j$, $B\le\min(3,3+j)$ and
$N\le\min(3,3-j)$.

| Gap-19 failure family | $p\bmod19$ | Compatible index supports |
| --- | ---: | ---: |
| Weight budgets | 1 | 413 |
| Weight budgets | 2 | 248 |
| Weight budgets | 10 | 88 |
| Odd subgroup | 1 | 128 |
| Odd subgroup | 7 | 96 |
| Odd subgroup | 11 | 64 |

Across both families 701 distinct supports remain. In particular the
budget case at $p\equiv8,12\pmod{19}$ is ruled out on every support.
The support projections are the same when the local tests also include
the two offset-34 quotients and all three `FurtherResidual` conditions.
A compatible support certifies a CRT class for these local tests.
Primality and the absence of forbidden divisors made from other primes
or from combinations of factors require separate checks.
[FurtherResidual](SierpinskiOffset29Residual.lean),
[PivotNeutral](SierpinskiResidualDivisorSearch.lean)

### The certified 42 progression

For the projected 42 progression at `13979c5`, $p=1+11695320n$ and
$Q=1+584766n$. Its four row-avoiding classes modulo $24035$ have
$p\equiv2$ for $n\equiv7746,22376,23421$ and $p\equiv10$ for
$n\equiv18604$. The subgroup case cannot occur in any of these four
classes. Gap-19 failure in the first three requires
$(B,N)\in\{(1,0),(2,1),(3,2)\}$. The fourth has $5\mid Q$ since
$n\equiv4\pmod5$. A failure there requires $v_5(Q)=1$ and
$(B,N)\in\{(1,2),(2,3)\}$. With $N=2$, the prime $5$ takes the
entire negative budget. With $N=3$, there must be exactly one other
negative-log factor and it has residue $10$. In particular the subfamily
$n\equiv42639\pmod{120175}$ is covered since $25\mid Q$ there.
[Certified 42 progression](SierpinskiResidual42.md)

| Certified prime $p$ | $(p\bmod19,p\bmod29)$ | Factorization of $Q$ | $(B,N)$ | Type II divisor at gap 19 |
| ---: | :---: | :--- | :---: | ---: |
| 3086267846256241921 | $(2,12)$ | $59\cdot191\cdot1487\cdot32077\cdot287087$ | $(5,4)$ | 70927668013 |
| 238807357825161696481 | $(10,22)$ | $5^2\cdot61458503\cdot7771336631$ | $(3,4)$ | 625 |

Both primes pass all twelve neutrality tests and avoid all 872 rows.
Of these, 179 are applicable to each index and the other 693 have
$d\nmid t$. The first prime is already covered by `fixed29`. The second
misses both lookups and is covered at gap 19 by the new criterion. Its
Type I gap-19 divisor is $1250$. With arbitrary factors it also admits
the Type II divisor $8415954467324$ at gap 29. The separate older result
`SierpinskiOffset29.decomposition_of_typeIDivisor` already applies because
$71\mid(29p+1)/30$ and $71\equiv13\pmod{29}$, so the second example
is covered before imposing the stronger `FurtherResidual` condition.
The two examples have their first split at gap 19, as verified by
exhausting both earlier gaps. [Offset29](SierpinskiOffset29.lean),
[FurtherResidual](SierpinskiOffset29Residual.lean)

Run the three row verifiers and the new checker from the repository root.
The new checks use Python's standard library and the existing Lucas verifier.

```sh
python3 -B research/sierpinski_check_factor_pairs.py
python3 -B research/sierpinski_check_437.py
python3 -B research/sierpinski_check_437_extension.py
python3 -B research/sierpinski_check_fixed19_structure.py
```
