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

## A uniform bound on the least usable scale

There is an absolute $c_0>0$ such that, among primes $p\le X$ with
$p\equiv1\pmod{20}$, all but $O(X\exp(-c_0(\log\log X)^2))$ admit a
weight-one split at an odd scale $H\le(\log p)^{1/3}$. In fact, for
the primes in $(\sqrt X,X]$ outside the exceptional set one can take
$H\le\lfloor(\tfrac12\log X)^{1/3}\rfloor$.

### Sieving each progression

Write $W=\log X$, $T=\lfloor(W/2)^{1/3}\rfloor$, and take $S$ to be all
positive odd $H\le T$. For odd $H$ we have $D_H=20H$. The common modulus
satisfies
$$
M=20\operatorname{lcm}\{H:H\in S\}\le20T^T=X^{o(1)}.
$$
For large $X$, $M\le X^{1/4}$. Every prime $p>\sqrt X$ is therefore
in a unit class modulo $M$. In each unit class $c\equiv1\pmod{20}$,
write $p=c+Mn$. The integers $n$ with $\sqrt X<c+Mn\le X$ form an
interval of length
$$
Y_c=\frac{X-\sqrt X}{M}+O(1)\ge\frac12 X^{3/4}
$$
for large $X$. These progressions account for disjoint sets of integers,
so $\sum_c Y_c\le X$.

Sieve at the primes in $y<q\le z$, where
$$
y=\exp(W^{1/3}),\qquad z=\exp(W^{2/3}/100).
$$
For large $X$ we have $2T<y<z<\sqrt{Y_c}$ and $y>5$. Every prime divisor
of $M$ is at most $\max(5,T)$, so $c+Mn$ is a bijection of residue classes
modulo $q$. For distinct $H_i,H_j\in S$, neither $H_i-H_j$ nor
$H_i+H_j$ is divisible by $q$, since both have nonzero absolute value
below $q$. The norm roots therefore forbid exactly
$$
\nu_c(q)=2\sum_{H\in S}\mathbf 1_{q\equiv b_{H,c}\ (D_H)}\le2T<q
$$
classes of $n$ modulo $q$. We count all surviving integers $n$ in the
interval, using only these norm exclusions.

### Uniform reciprocal-prime estimate

For every fixed $A>0$, Siegel–Walfisz gives the estimate
$$
\pi(t;D,b)=\frac{\operatorname{li}(t)}{\varphi(D)}
+O_A\bigl(t\exp(-\gamma_A\sqrt{\log t})\bigr)
$$
with $\gamma_A>0$, uniformly in the reduced class $b\pmod D$ and in
$D\le(\log t)^A$. Here $D_H\le20T\le(\log y)^2$ for large $X$, so the
estimate with $A=2$ applies throughout $y\le t\le z$. [Montgomery and Vaughan, *Multiplicative Number Theory I*, Corollary 11.21, equation (11.37)](https://ndl.ethernet.edu.et/bitstream/123456789/23715/1/Hugh%20L.%20Montgomery.pdf#page=401)

Partial summation with weight $1/t$ gives, for each $H,c$,
$$
\sum_{\substack{y<q\le z\\ q\equiv b_{H,c}\ (D_H)}}\frac1q
=\frac{\log\log z-\log\log y}{\varphi(D_H)}
+O\bigl((1+W^{1/6})\exp(-\gamma_2 W^{1/6})\bigr).
$$
The main term is the integral of $1/(t\log t)$ divided by
$\varphi(D_H)$. The two endpoint errors after division by $t$ are
$O(\exp(-\gamma_2\sqrt{\log y}))$. The integral of the error is bounded
by a constant times
$$
\int_y^\infty \exp(-\gamma_2\sqrt{\log t})\,\frac{dt}{t}
=2\int_{W^{1/6}}^\infty u\exp(-\gamma_2 u)\,du.
$$
Summing the errors over the $O(W^{1/3})$ scales thus costs
$O(W^{1/2}\exp(-\gamma_2 W^{1/6}))=o(1)$ uniformly in $c$.

The logarithm of the unrestricted sieve denominator satisfies
$$
\log G_c^*\ge\sum_{y<q\le z}\frac{\nu_c(q)}q
=(\log\log z-\log\log y)\sum_{H\in S}\frac{2}{\varphi(D_H)}+o(1).
$$
Here $\log\log z-\log\log y=\frac13\log W-\log 100$, and the harmonic
sum over odd scales gives $\sum_{H\in S}2/\varphi(D_H)\ge
\frac1{60}\log W-O(1)$. Consequently
$\log G_c^*\ge\frac1{180}(\log W)^2-O(\log W)$ uniformly in $c$.
In particular one can take $c_0=1/300$ for sufficiently large $X$.

### Truncating and summing the sieve bounds

For the normalized divisor weights in class $c$, Mertens' first theorem
gives, for large $X$,
$$
\mathbb E_c[\log d]
\le 2T\sum_{q\le z}\frac{\log q}{q}
=2T(\log z+O(1))\le3T\log z<0.04W.
$$
Also $\log\sqrt{Y_c}\ge 3W/8-(\log 2)/2>0.3W$. Thus Markov's inequality
retains at least half the denominator in $d\le\sqrt{Y_c}$. The large
sieve gives at most $8Y_c\exp(-c_0(\log W)^2)$ survivors in class $c$.
Summing $Y_c$ over the classes yields $O(X\exp(-c_0(\log W)^2))$.
The $O(\sqrt X)$ primes up to $\sqrt X$ are absorbed in this bound.
For every covered prime $p>\sqrt X$ the witness has $H\le T\le(\log p)^{1/3}$.
The threshold in this argument inherits the ineffectivity of
Siegel–Walfisz. [Mertens' first theorem, Montgomery and Vaughan, Theorem 2.7](https://ndl.ethernet.edu.et/bitstream/123456789/23715/1/Hugh%20L.%20Montgomery.pdf#page=69)

### Coprime ratios

The uniform theorem also holds with $\gcd(r,s)=1$, so $H$ is the greatest
common divisor of $Hr$ and $Hs$. Put
$R_H=\operatorname{rad}(H)=\prod_{\ell\mid H,\ \ell\ \mathrm{prime}}\ell$
and refine the input modulus to
$M'=\operatorname{lcm}(20,\{5HR_H:H\in S\})\le20T^{2T}=X^{o(1)}$.
For each $H$, lift $b_{H,c}$ from $D_H$ to $D'_H=D_H R_H=20HR_H$ and
keep the lifts $b$ for which $(c+b)/(5H)$ is coprime to $H$. As the lifts
vary by multiples of $D_H$, this quotient varies by multiples of $4$ and
runs over all residues modulo $R_H$. Exactly $\varphi(R_H)$ lifts remain,
all reduced modulo $D'_H$ since it has the same prime divisors as $D_H$.
These lifts ensure $\gcd(r,H)=1$ for $r=(p+q)/(5H)$. Any common divisor
of $r,s$ divides $H$ by the split equation, so $\gcd(r,s)=1$.

The local count is still at most $2T$ and the progression lengths still
sum to at most $X$. Since $D'_H\le20T^2\le(\log y)^3$ for large $X$,
the same partial summation with $A=3$ has total error
$O(W^{5/6}\exp(-\gamma_3 W^{1/6}))=o(1)$ over $O(T^2)$ lifts. The
coefficient contributed by the lifts at $H$ is
$$
\frac{2\varphi(R_H)}{\varphi(D'_H)}
=\frac{2\varphi(H)}{H\varphi(20H)}\ge\frac1{10H},
$$
using $\varphi(D'_H)=R_H\varphi(20H)$ and $\varphi(20H)\le20\varphi(H)$.
Thus the same harmonic lower bound and the same $c_0$ apply.

Pomerance and Weingartner's Theorem 1.3 gives a bound
$X\exp(-C(\log X)^{2/3})$ for exceptions to representing $5/n$ by three
unit fractions, for an absolute $C>0$ and sufficiently large $X$. The
uniform theorem here controls the size of $H$ in the prescribed
weight-one form. [Pomerance and Weingartner, Theorem 1.3](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf#page=2)
