# Exceptions to weight-one splits at several Sierpiński scales

Let $\mathcal H_2$ consist of primes $p>18001$ with $p\equiv1\pmod{180}$
for which $A=(p+4)/5$ is composite and has no divisor congruent to
$3\pmod4$. A positive integer $H$ is usable at $p$ if there are positive
integers $r,s$ with
$$
5Hrs=p(r+s)+H.
$$
This gives the weight-one split $5/p=1/(prs)+1/(Hr)+1/(Hs)$.
When $\gcd(p,5H)=1$, the equation also gives $r+s=kH$ and $5rs=pk+1$
for the positive integer $k=(r+s)/H$. The admissible scales for original
H2 are the positive integers $H$ with $4\nmid H$.
[Original H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean#L192),
[prime normal form](SierpinskiPrimeNormalForm.lean), and
[scale classification](SierpinskiAdmissibleScales.md) (`92c354d`, `90f9412`).

## Fixed finite sets of scales

Let $S$ be a fixed finite set of distinct admissible scales and put
$D_H=\operatorname{lcm}(20,5H)$. Then
$$
\#\{p\in\mathcal H_2:p\le X,\ H\text{ is unusable at }p\text{ for every }H\in S\}
\ll_S \frac{X}{(\log X)^{\kappa(S)}},\qquad
\kappa(S)=\frac32+\sum_{H\in S}\frac{2}{\varphi(D_H)}.
$$

### Norm roots and their disjointness

Set $M=\operatorname{lcm}(20,\{5H:H\in S\})$. For a unit class $c\pmod M$
with $c\equiv1\pmod{20}$, let $b_{H,c}\pmod{D_H}$ be defined by
$$
b_{H,c}\equiv9\pmod{20},\qquad b_{H,c}\equiv-c\pmod{5H}.
$$
The common modulus $5\gcd(4,H)$ divides $10$, on which $9\equiv-c$.
The Chinese remainder theorem gives a unique reduced class modulo $D_H$.
For a prime $q\equiv b_{H,c}\pmod{D_H}$ with $q\nmid M$, quadratic
reciprocity gives $(-5/q)=1$ because $q\equiv1\pmod4$ and
$q\equiv4\pmod5$. Thus $p^2\equiv-5H^2\pmod q$ specifies two distinct
nonzero classes for $p$. If $p>0$ belongs to one of them and
$p\equiv c\pmod M$, take
$$
U=q,\qquad V=(p^2+5H^2)/q,\qquad
r=(p+U)/(5H),\qquad s=(p+V)/(5H).
$$
Here $U\equiv-p\pmod{5H}$ and $UV\equiv p^2\pmod{5H}$. Since $U$ is a
unit modulo $5H$, also $V\equiv-p\pmod{5H}$. Both $r$ and $s$ are positive
integers, and expanding $UV=(5Hr-p)(5Hs-p)$ gives the split equation.
[Norm transfer](SierpinskiSquarePell.md#pell-divisors-for-square-heads)
and [fixed-scale sieve](SierpinskiFixedScaleDensity.md) (`f7fa9ad`).

If $q\nmid 5(H_i^2-H_j^2)$, a root at $H_i$ cannot be a root at $H_j$
because subtracting the two square congruences would make $q$ divide
$5(H_i^2-H_j^2)$. For distinct positive scales these differences are
nonzero. After omitting the primes dividing them, each eligible scale
therefore contributes its own two forbidden residues at $q$, even when
several eligibility conditions hold at the same prime.

### Large-sieve bound

For an interval of $Y$ consecutive integers, suppose that $\nu(q)$ of
the residue classes are forbidden at each prime $q$ in a finite set
$\mathcal Q$ of primes at most $\sqrt Y$, with $0\le\nu(q)<q$. Put
$P=\prod_{q\in\mathcal Q}q$ and
$$
g(d)=\prod_{q\mid d}\frac{\nu(q)}{q-\nu(q)}\quad(d\mid P),\qquad
G=\sum_{\substack{d\mid P\\d\le\sqrt Y}}g(d),\qquad
G^*=\prod_{q\in\mathcal Q}(1-\nu(q)/q)^{-1}.
$$
The large sieve bounds the number of survivors by $4Y/G$. Translation
reduces an arbitrary interval to $1,\ldots,Y$ with the same local counts.
The unrestricted divisor sum is $\sum_{d\mid P}g(d)=G^*$. Giving $d\mid P$
probability $g(d)/G^*$ makes $\Pr(q\mid d)=\nu(q)/q$, so
$$
\mathbb E[\log d]=\sum_{q\in\mathcal Q}\frac{\nu(q)\log q}{q}.
$$
If this expectation is at most $\frac14\log Y$, Markov's inequality gives
$G\ge G^*/2$. [Pomerance and Weingartner, §4, p. 10](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf#page=10)

### Counting H2 primes missing every scale

Write $B=2+2|S|$, $z=X^{1/(100B)}$ and $Y=\lfloor X\rfloor$. Sieve at
primes $\max(5,B)<q\le z$ with $q\nmid M$ and $q\nmid H_i^2-H_j^2$ for
every pair of distinct scales. Fix a unit class $c$ as above. Each missed
H2 prime $p>z$ in that class avoids $0\pmod q$ by primality and, for
$q\equiv3\pmod4$, also $-4\pmod q$ by the condition on $A$. The norm
roots are nonzero, and their primes satisfy $q\equiv1\pmod4$, so none of
these roots overlaps a baseline exclusion. The total number forbidden is
$$
\nu_c(q)=1+\mathbf 1_{q\equiv3\ (4)}
+2\sum_{H\in S}\mathbf 1_{q\equiv b_{H,c}\ (D_H)}\le B<q.
$$
Mertens' theorem in fixed progressions gives
$$
\log G^*=\sum_{q\in\mathcal Q}\frac{\nu_c(q)}q+O_S(1)
=\kappa(S)\log\log z+O_S(1).
$$
The quadratic error in the logarithm is summable since $B$ is fixed.
The primality and head exclusions contribute $1$ and $1/2$ to the
coefficient. Each scale contributes $2/\varphi(D_H)$ through its own
reduced class. The fixed finite set of omitted primes affects the
bounded term. [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf#page=1)

The expectation is at most $B\sum_{q\le z}(\log q)/q=B\log z+O_S(1)$ by
Mertens' first theorem, hence at most $\frac14\log Y$ for large $X$.
For each fixed $c$ we can count all integers in $[1,Y]$ surviving its
exclusions. Summing their bounds over the finitely many $c$ and adding
$O(z)$ for small primes and $O_S(1)$ for the prime divisors of $M$ proves
the result.

For $S=\{H\le T:H\text{ odd}\}$, the inequality
$\varphi(D_H)\le D_H\le20H$ gives
$$
\sum_{H\in S}\frac{2}{\varphi(D_H)}
\ge\frac1{10}\sum_{\substack{H\le T\\H\ \mathrm{odd}}}\frac1H
=\frac1{20}\log T+O(1).
$$
Thus for every fixed $K>0$ one can fix a finite $S$ for which the missed
count is $O_K(X/(\log X)^K)$.
