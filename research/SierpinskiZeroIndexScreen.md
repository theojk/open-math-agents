# An exact small-prime screen in the zero index class

This check starts from commit `f8d8c4c`. The target is a prime
$p=1+278460t$ in the 260 index classes, outside the 872 pair rows and
55 global rows, with the parent H2 head condition, twelve neutral
quotients, and `FurtherResidual`.
[H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean)
[Twelve quotients](SierpinskiTwelveQuotients.lean)
[`FurtherResidual`](SierpinskiOffset29Residual.lean)

## Earlier examples

The index and row columns below were recomputed with the existing
`residue_tables` checker. The seven previously certified twelve-neutral
examples all miss at least one of the requested index or row conditions.

| Prime | Index mod 24150 | In the 260 | Pair hits | Global hits | Neutral quotients |
| ---: | ---: | :---: | ---: | ---: | ---: |
| 235251638891369101 | 21735 | yes | 1 | 0 | 12 |
| 402349005103501 | 13225 | no | 7 | 1 | 12 |
| 140641834232155003021 | 22287 | yes | 3 | 1 | 12 |
| 11206710827577721 | 17682 | yes | 4 | 0 | 12 |
| 11757489444071281 | 5418 | no | 6 | 2 | 12 |
| 3086267846256241921 | 7602 | no | 0 | 1 | 12 |
| 238807357825161696481 | 3738 | no | 0 | 2 | 12 |
| 2160815627881 | 7728 | yes | 0 | 0 | 3 |
| 1701715964037743253601 | 1610 | yes | 0 | 0 | 5 |
| 220817162092758171538918320001 | 0 | yes | 0 | 0 | 2 certified, Q3 fails |

The examples in the second, eighth and ninth rows satisfy
`FurtherResidual`. The last row is the previous zero-class square-head
example. Its divisor $400363837\equiv7\pmod9$ is odd and divides
$(p+9)/5$, so it also divides $Q_3=(p+9)/10$.
[Earlier twelve-neutral examples](SierpinskiAdaptive42.md)
[Two row-avoiding 42 examples](SierpinskiResidual42.md)
[Gap-19 example](SierpinskiReciprocal19.md)
[Class-1610 seed](SierpinskiSquarePell1610.md)
[Zero-class square head](SierpinskiZeroSquareFactors.md)

## Finite sieve

The existing [row loader](sierpinski_check_square_pell_variable.py)
gives $L=1863037453200$ as the least common multiple of $24150$,
the 872 pair periods $dm$, and the 55 global periods. The checker
verifies that class zero is in the 260 and that every covered residue
is nonzero. Thus $t=Lj$ has the required index and misses all rows.
Also $(p+29)\bmod430=30$ and $(p+4)\bmod25=5$, so the two
congruence conditions in `FurtherResidual` hold.

The sieve takes the polynomials in $j$ for $p$, the twelve quotients in
[checker order](sierpinski_check_adaptive42.py), and $Q_{29}=(29p+1)/30$.
Every constant term is one. For each small prime $q$ it removes roots
of $p$ modulo $q$, roots of a quotient with $q$ outside that quotient's
allowed residues, and roots of $Q_{29}$ with $q$ outside `Allowed29`.
The bound on $q$ is strictly less than $p(1)$, so a divisor of $p$
in this sieve proves compositeness. At $Q_{29}$ the sieve tests
individual primes, with products of factors to be checked separately.

```sh
python3 -B research/sierpinski_zero_index_screen.py 10000000 --prime-bound 300000 > survivors.txt
sha256sum survivors.txt
```

The inclusive range $1\le j\le 10000000$ leaves 32 indices, with
SHA-256 `7144779b629a2c1d5806c30f04246733358c1cfdf8d7ba79137cdbdae5a0bb2c`.
The final run covers $1\le j\le 10^9$ using primes up to $3000000$
and segments of length $10000000$. The largest prime used is $2999999$.

| Inclusive interval | Small-prime sieve survivors |
| --- | ---: |
| $1$ through $10^8$ | 43 |
| $10^8+1$ through $5\cdot10^8$ | 202 |
| $5\cdot10^8+1$ through $10^9$ | 252 |
| Entire final range | 497 |

The SHA-256 of the final ordered list, with one decimal index and
one LF per line, is
`b23d7914bd1960bad4855dbe10185376b20776253d10cb1fc66c0246d0d3350d`.
The certificate checker reruns the sieve and matches that list against
the rejection records in order. Each record `[j, i, d]` carries one
of the following exact obstructions.

- For 262 indices, `i = 0` and `d` is a strong compositeness witness for $p$.
- For 54 indices, `i = -1` and a recursive Lucas certificate proves that
  $Q_1$ is prime. The head must be composite.
- For 181 indices, `i` names a quotient and `d` is an actual divisor
  in a forbidden residue. The file uses index 13 for $Q_{29}$.

These obstructions exhaust the specified finite range. The verifier uses
integer arithmetic, checks the complete predecessor factorizations for
Lucas certificates, and uses trial division for primes at most $10^6$.
GMP probable-prime tests and factor searches were used in discovery.
The verifier requires only the Python standard library.
[Certificates](sierpinski_zero_index_certificates.json)

```sh
python3 -B research/sierpinski_zero_index_screen.py 1000000000 --prime-bound 3000000 --segment-size 10000000 > survivors.txt
sha256sum survivors.txt
python3 -B research/sierpinski_check_zero_index_screen.py
```

## Certified partial example

At $j=707245094$, the index is $t=1317624098713954600800$ and
$p=366905606527887798138768001$. A Lucas certificate proves primality.
The head $Q_1=199489\cdot367845451656871103809$ has two certified
prime factors, both $1\pmod4$. The example belongs to class zero and
misses all 927 rows.

All three `FurtherResidual` conditions hold. The offset-29 quotient
$354675419643624871534142401$ is prime and $1\pmod{29}$. The other
conditions follow from the two fixed congruences above.

Eleven of the twelve quotients are neutral. The sole failure is
$Q_7=(5p+1)/6$, with
$$
Q_7=83161034603\cdot3676657867067267,
\qquad 83161034603\equiv3\pmod5.
$$
The checker verifies the complete prime factorization of every neutral
quotient. Every requested predicate has a determined status for this
example. A separate direct search gives $H=5$ and $U=2174$ for this prime.
With $r=14676224261115511925550807$ and
$s=2476903847315496250798289164254139404026371808338$ one obtains
$25rs=p(r+s)+5$, hence a decomposition with denominators $prs,5r,5s$.

## Decompositions for every prime at the first billion indices

For every $1\le j\le10^9$, if $p=1+278460Lj$ is prime, then $5/p$
is a sum of three positive unit fractions. The
[independent decomposition checker](sierpinski_check_zero_index_decompositions.py)
verifies the residues from the small-divisor sieve against the original
quotient numerators. The step of the progression is a multiple of
every fixed quotient denominator, so each justified exclusion at a
residue modulo $d$ applies to every index in that residue. A proper
divisor of $p$ proves compositeness. A forbidden divisor of a quotient
implies a decomposition for prime $p$ by
[the twelve-quotient theorem](SierpinskiTwelveQuotients.lean) or
[the offset-29 theorem](SierpinskiOffset29Residual.lean).
Both theorems apply since $p\equiv1\bmod278460$.

This accounts for 999,999,503 indices. For each of the remaining 497,
the checker finds $H,U>0$ with $UV=p^2+5H^2$, forms $r=(p+U)/(5H)$
and $s=(p+V)/(5H)$, and checks the three positive denominators using exact
rational arithmetic. This last check works whether $p$ is prime or composite.
The hash of these indices agrees with the independent cc1 run above.
The enumeration and rational identities were tested on Acer in Python.
The two theorems that justify the divisor tests are formalized in Lean.

Run `python3 -B research/sierpinski_check_zero_index_decompositions.py --billion`
from the project root to reproduce the full check. Omitting the option
checks the first ten million indices using a smaller divisor bound and
32 stored direct witnesses.


## Periodic consequences beyond the search interval

Let $S=278460L$. Suppose $U,V>0$ give a factor pair at $p_0$ with
$UV=p_0^2+5H^2$ and $5H$ dividing both $p_0+U$ and $p_0+V$. For any
nonnegative $m$, put
$$
p=p_0+5HUm,\qquad V'=V+10Hp_0m+25H^2Um^2 .
$$
Expansion gives $UV'=p^2+5H^2$. Both divisibilities persist since
$p-p_0$ and $V'-V$ are multiples of $5H$. Thus the same $H,U$ give
three positive denominators for every such $p$.

A witness at index $j$ therefore gives a candidate period
$T=5HU/\gcd(5HU,S)$ in the progression $p=1+Sj$. The checker verifies
the witness again at the least nonnegative residue $j_0=j\bmod T$, so
the conclusion includes every nonnegative index in the class. Among
the 497 final witnesses it finds 324 distinct classes with prime period,
over 222 distinct primes. If $R_q$ is the set of verified residues at
a prime period $q$, the Chinese remainder theorem gives their union
the exact density
$$
1-\prod_q(1-|R_q|/q).
$$
The checker bounds this rational number strictly between $0.628$ and
$0.629$. Thus a finite set of explicit formulas covers more than 62.8%
of **all indices** in the infinite progression, including composite values
of $p$. This count uses one full common period as its denominator.

For example the class $j\equiv39\bmod41$ uses $H=5,U=574$, and
$j\equiv501\bmod1087$ uses $H=5,U=2174$. The latter contains the
certified eleven-quotient example at $j=707245094$.


Each of these 324 classes also contains infinitely many original H2 primes
by the project's written [fixed-progression lower sieve](SierpinskiFixedScaleDensity.md#lower-bound-in-a-progression-through-an-h2-seed).
To see why the sieve applies without having to find a prime seed in
every class, write $P=1+Sr$ for the least index residue $r$ of period $q$,
and $M=Sq$. The checker verifies $\gcd(P,M)=1$ and, for $q\equiv3\bmod4$,
$q\nmid P+4$. Since $S$ is a multiple of $180$ and $25$, the primes
dividing $S$ divide $P+4$ only at $5$, where the valuation is one.
Consequently the largest divisor $T$ of $P+4$ supported on primes
dividing $M$ has $T/5$ supported on primes $1\bmod4$. These and
$P\equiv1\bmod180$ are the only properties of the seed used in the
construction of $E_0,C,E,R$ in the linked proof. That construction
adds an auxiliary prime square to the head and the sieve supplies
$\gg_{r,q} X/(\log X)^{3/2}$ original H2 primes $p\le X$ in this class.
The numerical density 62.8% above counts all indices in a period.


Lean 4.33.1 checked the [324 certificates](SierpinskiZeroIndexPeriodCertificates.lean)
and the [official decomposition for every listed class](SierpinskiZeroIndexFixedLifts.lean)
with `--trust=0` at commit `c74cbb7`. The final theorem
`decomposition_of_listed_class` uses `propext`, `Classical.choice`
and `Quot.sound`. The Python checker compares every residue and
period in its CRT calculation against this Lean table.
