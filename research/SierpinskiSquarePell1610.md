# A square-head Pell seed in class 1610

Acer's seed has $Q=18448392689$, $P=5Q^2-4=1701715964037743253601$,
and $t_0=(P-1)/278460=6111168440845160$. The checker proves that
$P$ and $Q$ are prime and $Q\equiv1\pmod4$. Thus the H2 cofactor
$(P+4)/5=Q^2$ is composite and all its divisors are $1\pmod4$.
The index reduces to $1610\pmod{24150}$ in the 260 surviving classes.
It misses every one of the 872 pair rows and 55 additional progression
rows. [Pair rows](SierpinskiPairSupport.md) and [260 classes](SierpinskiIndex24150.lean)

## Exact checks at the seed

The three `FurtherResidual` conditions hold. The quotient
$(29P+1)/30=1644992098569818478481$ is prime. Its two distinct positive
divisors are $1$ and the quotient itself, both $1\pmod{29}$. Also
$(P+29)\bmod 430=150$ and $(P+4)\bmod25=5$, so the premise of the
implication at 25 is false. [FurtherResidual predicate](SierpinskiOffset29Residual.lean)

The complete prime factorization of the old norm is
$$
P^2+20=3\cdot7\cdot3001\cdot567049638194677501\cdot81034093516821872701.
$$
The five primes are distinct. Its 32 positive divisors give residues
$\{1,3,7\}\pmod{10}$, whereas the $H=2$ transfer requires
$-P\equiv9\pmod{10}$.

The quotient numbers follow `quotient_specs` in the checker. For a neutral
quotient, the listed prime factors are complete and each is $1$ in the
required modulus. For a failed test the checker verifies a prime divisor
in a forbidden residue. [Twelve quotient predicates](SierpinskiTwelveQuotients.lean)

| # | Quotient | Required residue | Certificate |
| ---: | --- | --- | --- |
| 1 | $(P+4)/5$ | $1\bmod4$ | Neutral, $Q^2$ |
| 2 | $(4P+1)/5$ | $1\bmod4$ | Neutral, prime $1361372771230194602881$ |
| 3 | $(P+9)/10$ | $1\bmod9$ | Neutral, prime $170171596403774325361$ |
| 4 | $(9P+1)/10$ | $1\bmod9$ | $221957\equiv8$ |
| 5 | $(P+14)/15$ | $1\bmod7$ | $109302779\equiv5$ |
| 6 | $(14P+1)/15$ | $1\bmod7$ | $157\equiv3$ |
| 7 | $(5P+1)/6$ | $1\bmod5$ | $59\equiv4$ |
| 8 | $(20P+1)/21$ | $1\bmod5$ | $27597793757\equiv2$ |
| 9 | $(P+5)/6$ | $1\bmod5$ | $258827\equiv2$ |
| 10 | $(P+20)/21$ | $1\bmod5$ | Neutral, prime $81034093525606821601$ |
| 11 | $(P^2+5)/6$ | $1\bmod5$ | $47\equiv2$ |
| 12 | $(P^2+20)/21$ | $1\bmod5$ | Neutral, the three remaining factors of the old norm |

For $(d,v)=(5,11)$ the [Pell transfer](SierpinskiSquarePell.md) at
commit `4cba896` gives $H=110$. The checker verifies that
$U=243890349$ divides $F_+=5(Q+5)^2+121$ and is $-P\pmod{550}$.
The complementary norm divisor is $11873521171027992954217589503389449$.
At the seed the three unit-fraction denominators from this transfer are
$113665403525208652557472585431055045045302066186286231724875625290480539$,
$340343192807597428790$, and $2374704234205938934036325449328610$.

## A fixed progression through the seed

Put $B=278460$, $C=5Q^2$, and $L=1863037453200$. The checker computes
$L$ as the least common multiple of $24150$, the pair-row periods $dm$,
and all 55 additional periods. Take
$$
E=\operatorname{lcm}(BL,5H,U,5QC)
 =264809382173995850462556648074093042336506121842695144000,
\qquad p=P+Ek,\quad k\ge0.
$$
The index $t=(p-1)/B$ has $t\equiv t_0\pmod L$. Hence it stays in
class 1610 and misses both row collections throughout the progression.
Also $U\mid p^2+5H^2$, $U\equiv-p\pmod{5H}$ and $p$ is coprime to $5H$.
For $V=(p^2+5H^2)/U$ the congruence $UV\equiv p^2\pmod{5H}$ then gives
$V\equiv-p\pmod{5H}$. Thus the positive integers
$r=(p+U)/(5H)$ and $s=(p+V)/(5H)$ satisfy $5Hrs=p(r+s)+H$, and
$(prs,Hr,Hs)$ gives a decomposition of $5/p$ for every $k\ge0$.

Write $p=Cb-4$, where $b=1+(E/C)k$. The checker verifies
$\gcd(P,E)=1$, $4\mid E/C$, and $5Q\mid E/C$. Since the primes of $C$
are $5,Q$, every prime of $E$ already divides $E/C$. Consequently
$b\equiv1\pmod4$ and $\gcd(b,E)=1$ for every $k$, and the H2 cofactor
is $Q^2b$ with exact $Q$-adic valuation two.

## Infinitely many H2 primes

Apply the prior fixed-progression half-dimensional sieve at commit
`e11e1a8` with the fixed scale $C$ and reduced prime class $P\bmod E$.
For squarefree $d$ supported on primes $\ell\equiv3\pmod4$ outside
$E$, the condition $d\mid b$ adds exactly one reduced class
$p\equiv-4\pmod d$ to the progression. Its density is
$1/\varphi(d)$, and Bombieri–Vinogradov supplies the sum of the
remainders for $d\le D=X^{1/2}/(\log X)^K$ with $K$ sufficiently
large since $E$ is fixed. The lower sieve at
$z=D^{1/(1+\delta)}$ gives at least
$c_E\sqrt\delta\, X/(\log X)^{3/2}$ candidates avoiding bad primes
below $z$, for fixed sufficiently small $\delta>0$ and large $X$.

Because $b\equiv1\pmod4$, $\gcd(b,E)=1$, and $z^4>(X+4)/C$, a candidate
with a bad prime has exactly two factors $3\pmod4$ counted with
multiplicity, both at least $z$. The earlier large-factor estimate bounds
these candidates by $O_C(\delta^{3/2} X/(\log X)^{3/2})$. It counts
prime pairs $n,Cmq_1n-4$ after writing $b=mq_1q_2$ and dropping the
progression for the upper bound. Choosing $\delta$ sufficiently small
for the fixed $E,C$ leaves $\gg_{E,C} X/(\log X)^{3/2}$ primes with
every factor of $b$ congruent to $1\pmod4$. Their cofactors $Q^2b$
are composite and all their divisors are $1\pmod4$. The same lower
bound holds for nonsquare heads after discarding the $O(\sqrt X)$
square values of $b$.
[Prior sieve and large-factor estimate](SierpinskiZeroSquareFactors.md#prime-subfamily-for-arbitrary-index-moduli)

The certified `FurtherResidual` and $H=2$ results apply at the seed $P$.
The finite checks use recursive Lucas certificates with trial division
at the leaves. Run the checker from the repository root.
[Exact checker](sierpinski_check_square_pell_1610.py)

```sh
python3 research/sierpinski_check_square_pell_1610.py
```
