# The zero residue in finite Sierpiński covers

Let $P(n)=1+An$ with $A>0$ an integer. A row supplies three positive
integer denominators for $5/P(n)$ by evaluating three fixed rational
functions in $n$. A row may impose additional restrictions on $n$.

**Theorem.** Given any finite list of such rows and any prescribed
period $L_0$, there is a multiple $L$ of $L_0$ such that every
positive $n\equiv0\pmod L$ misses every row.
The same statement holds for $m/(b+An)$ and $k$ terms whenever
$m,b$ are positive integers and $m>kb$.

**Proof.** Write a rational function as $Q(n)+R(n)$ by polynomial
division, with $Q\in\mathbb Q[n]$ and $R(n)\to0$. For a common
denominator $D$ of the coefficients of $Q$, every $Q(n)$ at integer
$n$ lies in $D^{-1}\mathbb Z$. If the function takes integral values
at arbitrarily large positive integers, then $R(n)$ is zero at
arbitrarily large integers, since $|R(n)|<1/D$ there. Thus the
function is a polynomial.

Discard rows with finitely many successes. In every other row, the
denominators $F_1,\ldots,F_k$ are polynomials, are eventually
positive, and satisfy the identity $m/(b+An)=\sum_i1/F_i(n)$
as rational functions. The identity follows by clearing denominators
at infinitely many integers.

Every $F_i$ is positive on the whole real interval $[0,\infty)$.
If any had a zero there, let $x_*$ be the largest such zero among
all the polynomials. Just to the right of $x_*$ all the $F_i$ are
positive. The reciprocal of a polynomial vanishing at $x_*$ tends
to $+\infty$ from the right, while $m/(b+Ax)$ stays bounded.
Consequently all $F_i(0)>0$. If they were all integral, evaluating
at zero would give $m/b\le k$. At least one $F_i(0)$ is therefore
nonintegral.

Take $L$ to be a common multiple of $L_0$ and the coefficient
denominators of the retained polynomials, larger than every positive
index covered by a discarded row. For $n\equiv0\pmod L$, each
$F_i(n)-F_i(0)$ is an integer. The nonintegral constant term
prevents every retained row from succeeding. $\square$

Schinzel proved the three-term integer-polynomial case in Theorem 2
and proposed the $k$-term version immediately after it. The proof
above gives that version and the simultaneous rational-function
obstruction. [Schinzel, *On sums of three unit fractions with polynomial denominators*](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-28/issue-none/On-sums-of-three-unit-fractions-with-polynomial-denominators/10.7169/facm/1538186694.full)

## Application to the residual indices

Use $A=278460T$ for any of the [31 residual triples](SierpinskiPairSupport.md),
including $T=42$ and $T=138$. Any finite collection of Type I and II
identities whose parameters are rational functions of the index is
subject to the theorem, since their reconstructed denominators are
rational functions too. A formula in a row's own affine index
becomes a rational function of $n$ by substitution.

For example, the 872 pair rows loaded by
[`load_covers`](sierpinski_check_pair_support.py) in `133ef40` have
joint period $M=4\prod_{q\in U}q=186303745320$, where $U$ is the
ten-prime set in the support note. This is the least common multiple
of $d\ell$ over all rows $t/d\equiv a\pmod\ell$. Each $a$ is nonzero,
so all $t\equiv0\pmod M$ miss the rows. Both $42$ and $138$ divide $M$.
After adding any finite list of formulas, the theorem still leaves
every $t=TLj$ with $j>0$ uncovered for some $L$ with $M\mid TL$.
Dirichlet's theorem gives infinitely many prime $p=1+278460TLj$.
A search choosing unrestricted divisors from the input goes beyond
the finite-list hypothesis.

## Finite algebraic relations

The obstruction also applies in density if each denominator is
chosen as an integer root of one of finitely many nonzero
polynomials in $\mathbb Q[n,Y]$. Factor them over $\mathbb Q(n)$
as polynomials in $Y$. Outside finitely many specializations,
linear factors yield a finite list of rational functions.
For each irreducible factor of degree at least two, an integer
root at $n$ forces its specialized Galois group to be intransitive,
whereas the generic group is transitive. Quantitative Hilbert
irreducibility therefore bounds these exceptional $1\le n\le X$
by $O(\sqrt X\log X)$. [Zywina, Theorem 1.2 (Cohen–Serre)](https://pi.math.cornell.edu/~zywina/papers/Quantitative-HIT.pdf)

Apply the elementary theorem to all triples from the linear
factors. On its progression $n\equiv0\pmod L$, at most
$O(\sqrt X\log X)$ indices up to $X$ can succeed using any of the
given algebraic relations. The prime number theorem in arithmetic
progressions gives $\asymp X/\log X$ indices there with $P(n)$ prime.
Thus the fraction of those primes covered by the relations tends to zero.
