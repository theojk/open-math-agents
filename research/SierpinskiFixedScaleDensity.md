# Fixed scales cover relative density one in original H2

Let $\mathcal H$ be the primes $p>18001$ with $p\equiv1\pmod{180}$
and composite head $A=(p+4)/5$ having no divisor congruent to
$3\pmod4$. A positive integer $H$ is usable at $p$ if there are positive
integers $r,s$ with $5Hrs=p(r+s)+H$. They give
$5/p=1/(prs)+1/(Hr)+1/(Hs)$. [Original H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean#L192)

For each fixed $H>0$ with $4\nmid H$, put $D=\operatorname{lcm}(20,5H)$.
Then
$$
\#\{p\in\mathcal H:p\le X,\ H\text{ is unusable at }p\}
\ll_H \frac{X}{(\log X)^{3/2+2/\varphi(D)}}.
$$

## Prime norm divisors

Primes dividing $5H$ account for finitely many inputs. For each unit
class $c\pmod{5H}$ compatible with $p\equiv1\pmod{20}$, choose the class
$b_c\pmod D$ via
$$
b_c\equiv9\pmod{20},\qquad b_c\equiv-c\pmod{5H}.
$$
The common modulus is $5\gcd(4,H)$, which divides $10$. On it,
$-c\equiv-1\equiv9$, so CRT gives a unique class. It is reduced since
both prescribed residues are units.

If $q$ is a prime in this class, then $q\nmid 10H$ and
$(-5/q)=(-1/q)(q/5)=1$ by reciprocity, since $q\equiv1\pmod4$ and
$q\equiv4\pmod5$. Thus $x^2\equiv-5H^2\pmod q$ has two distinct
nonzero roots. If $p\equiv c\pmod{5H}$ lies in either root class,
take $U=q$ and $V=(p^2+5H^2)/U$. We have $U\equiv-p\pmod{5H}$ and
$UV\equiv p^2\pmod{5H}$. Inverting $U$ gives $V\equiv-p\pmod{5H}$.
Consequently $r=(p+U)/(5H)$ and $s=(p+V)/(5H)$ are positive integers.
Expanding $(5Hr-p)(5Hs-p)=p^2+5H^2$ gives the required identity.
[Norm transfer](SierpinskiSquarePell.md#pell-divisors-for-square-heads),
[scale classification](SierpinskiAdmissibleScales.md).

## Upper bound for missed primes

Fix $c$, put $z=X^{1/100}$, and sieve only at primes $5<q\le z$ with
$q\nmid 10H$. Apart from the $O(z)$ primes $p\le z$ and the finitely
many primes dividing $5H$, every missed prime in class $c$ avoids

- $0\pmod q$, by primality.
- $-4\pmod q$ when $q\equiv3\pmod4$, since otherwise $q\mid A$.
- the two root classes when $q\equiv b_c\pmod D$, by the norm divisor construction.

The second and third conditions apply at disjoint sets of primes.
At each prime the forbidden classes are distinct, with count
$$
w_c(q)=1+\mathbf 1_{q\equiv3\ (4)}+2\mathbf 1_{q\equiv b_c\ (D)}\le3<q.
$$
Write $P_z$ for the product of the sieve primes. For $d\mid P_z$ set
$g_c(d)=\prod_{q\mid d}w_c(q)/(q-w_c(q))$. Mertens' theorem in fixed
progressions gives
$$
G_c^*=\sum_{d\mid P_z}g_c(d)
=\prod_{q\mid P_z}(1-w_c(q)/q)^{-1}
\asymp_H (\log z)^{3/2+2/\varphi(D)}.
$$
Indeed, the logarithm of the product differs from
$\sum_{q\mid P_z}w_c(q)/q$ by $O(1)$. The three terms of $w_c(q)$
contribute $1$, $1/2$, and $2/\varphi(D)$ to the coefficient of
$\log\log z$. Omitting finitely many primes affects the bounded term.
[Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf#page=1)

Let $N=\lfloor X\rfloor$. The large-sieve upper bound on integers
$1\le n\le N$ avoiding these classes is $4N/G_c$, with
$G_c=\sum_{d\mid P_z,\ d\le\sqrt N}g_c(d)$. To control this truncated
Selberg denominator, give each $d\mid P_z$ probability $g_c(d)/G_c^*$.
Then $\Pr(q\mid d)=w_c(q)/q$, and Mertens' estimate gives
$$
\mathbb E[\log d]=\sum_{q\mid P_z}\frac{w_c(q)\log q}{q}
\le 3\log z+O(1).
$$
By Markov's inequality the mass of $d>\sqrt N$ is at most
$(3\log z+O(1))/(\tfrac12\log N)<1/2$ for large $X$. Thus
$G_c\ge G_c^*/2$. We bounded all integers avoiding the classes for
this $c$, so imposing $p\equiv c\pmod{5H}$ only reduces the count.
Sum over the finitely many $c$ and add the small and excluded primes.
Since $z=X^{1/100}$ and $H$ is fixed, these contributions are absorbed
in the stated bound. The constants can be taken uniformly over $c$
for fixed $H$. [Large-sieve inequality, Pomerance and Weingartner, §4](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf#page=10)

## Lower bound in a progression through an H2 seed

Fix a progression $p\equiv P\pmod m$ with $m\ge1$, a seed $P\in\mathcal H$,
and $\gcd(P,m)=1$. It contains $\gg_{P,m} X/(\log X)^{3/2}$ members of
$\mathcal H$ up to $X$. To check the hypotheses of the earlier
fixed-progression sieve, put
$$
M=\operatorname{lcm}(m,180),\qquad
T=\prod_{\ell\mid M,\ \ell\ \mathrm{prime}}\ell^{v_\ell(P+4)},\qquad
E_0=\operatorname{lcm}(M,4T\operatorname{rad}(M)),
$$
where $\operatorname{rad}(M)$ is the product of the distinct primes
dividing $M$. Because $P$ is an H2 input and $5\mid M$, the integer
$T/5$ has only prime factors $1\pmod4$. Choose a prime $a\equiv1\pmod4$
outside $M$. With $C=Ta^2$ and $E=E_0a^3$, fix the class $R\pmod E$ by
$$
R\equiv P\pmod{E_0},\qquad R\equiv C-4\pmod{a^3}.
$$
This class is reduced since $P$ is coprime to $M$ and $R\equiv-4\pmod a$.
For positive $p\equiv R\pmod E$, the cofactor $b=(p+4)/C$ is integral
and $b\equiv1\pmod4$ because $C\equiv1\pmod4$ and $p\equiv1\pmod4$.
For every prime $\ell\mid M$, the congruence modulo $E_0$ pins
$v_\ell(p+4)=v_\ell(P+4)=v_\ell(C)$. At $a$, the second congruence gives
$b\equiv1\pmod a$. Thus $\gcd(b,E)=1$, and $C\mid E$. These conditions
allow primes dividing $m$ to divide $P+4$, including arbitrary fixed
powers of $5$ in $m$.

For each squarefree $d$ supported on primes $\ell\equiv3\pmod4$ with
$\ell\nmid E$, the condition $d\mid b$ adds the reduced congruence
$p\equiv-4\pmod d$. The count is
$\operatorname{Li}(X)/(\varphi(E)\varphi(d))$ plus the prime progression
error for one class modulo $Ed$. Since $E$ is fixed, Bombieri–Vinogradov
bounds the sum of absolute errors through level
$L=X^{1/2}/(\log X)^B$ by $O_E(X/(\log X)^3)$ for $B$ sufficiently
large. The local density $1/(\ell-1)$ on these primes has dimension
$1/2$ by Mertens' theorem. At $y=L^{1/(1+\delta)}$ with fixed
$0<\delta<1/4$, the half-dimensional lower sieve gives at least
$c_E\sqrt\delta\,X/(\log X)^{3/2}$ surviving primes for large $X$, with
$c_E>0$ independent of $\delta$. The lower sieve function at
$1+\delta$ is a positive constant times
$(1+\delta)^{-1/2}\int_1^{1+\delta}(t(t-1))^{-1/2}\,dt$.
[Fixed-progression sieve, commit `e11e1a8`](SierpinskiZeroSquareFactors.md#prime-subfamily-for-arbitrary-index-moduli),
[half-dimensional lower sieve, Lemma 2](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf#page=3).

Since $b\equiv1\pmod4$ and $\gcd(b,E)=1$, a survivor with a prime
factor $3\pmod4$ has an even number of these factors counted with
multiplicity, all at least $y$. As $y^4>Y=(X+4)/C$ for large $X$, it has
exactly two, say $b=vq_1q_2$ with $y\le q_1\le q_2$, where the prime
factors of $v$ are all $1\pmod4$. The large-factor estimate from
`e11e1a8` applies with this $C$ because it drops the progression. For
fixed $v,q_1$, put $J=Cvq_1$ and $W=Y/(vq_1)$. The large sieve counts
primes $y\le n\le W$ with $Jn-4$ prime by
$O(WJ/(\varphi(J)(\log W)^2))$, uniformly in the odd integer $J$.
Indeed, $n(Jn-4)$ has one zero modulo $2$ and each prime dividing $J$,
and two at other primes. Both prime values exceed the sieve cutoff
$W^{1/100}<y$. The same denominator truncation as above applies, and
the local factors give
$\prod_{\ell\le W^{1/100}}(1-w(\ell)/\ell)\ll
(J/\varphi(J))/(\log W)^2$, where $w(\ell)$ counts the zeros. This also
counts the case $q_1=q_2$. In the product bound, the ratio of each local
factor to $(1-1/\ell)^2$ is at most one except at $2$ and primes of $J$,
where it is $(1-1/\ell)^{-1}$.

Since $\log W\ge\log y\gg\log X$ for nonempty ranges, summation gives
$$
\ll_C \frac{X}{(\log X)^2}
\left(\sum_{\substack{v\le Y/y^2\\\text{all prime factors of }v\text{ are }1\bmod4}}
\frac1{\varphi(v)}\right)
\left(\sum_{\substack{y\le q_1\le\sqrt Y\\q_1\ \mathrm{prime}}}\frac1{q_1}\right)
\ll_C \delta^{3/2}\frac{X}{(\log X)^{3/2}}.
$$
The first sum is $O(\sqrt{\log(2Y/y^2)})$ by the Euler product with
factors $1+\ell/(\ell-1)^2$ for $\ell\equiv1\pmod4$ up to $Y/y^2$.
For sufficiently large $X$, $\log(2Y/y^2)\le2\delta\log X$. The second
sum is $\log(1+\delta)+o(1)$ by Mertens' theorem. The implied constants
are independent of $\delta$. Fix $\delta$ small enough that this upper
bound is less than half the lower-sieve bound. Every remaining prime
has head $(T/5)a^2b$, which is composite and has only prime factors
$1\pmod4$. Discard $p\le18001$ to obtain the claimed lower bound.

## Relative density

The established lower bound $\gg X/(\log X)^{3/2}$ holds for original
H2 and for its restriction to the residual progression
$p\equiv1\pmod{278460}$. In either population the missed proportion is
$O_H((\log X)^{-2/\varphi(D)})$. In each fixed progression through a
reduced H2 seed as above, the same upper bound for the count follows
by inclusion, so the missed proportion is
$O_{H,P,m}((\log X)^{-2/\varphi(D)})$ within that progression's H2 inputs.
[Established H2 lower bound, commit `5e37938`](SierpinskiWeightTwoDensity.md#counting-h2-primes).

For any fixed finite set $S$ of scales with $4\nmid H$ for every
$H\in S$, sum the missed proportions over $H\in S$. In each of these
populations all scales in $S$ therefore work simultaneously on a
relative density-one subset. Taking $K+1$ distinct scales shows that
the number of usable scales exceeds any fixed $K$ on a subset of
relative density one.

These are density statements. Universal coverage at a fixed scale can
fail, as it does at $H=3$ and $p=5847661$. The twelve-neutral subset is
outside the scope of the density conclusions.
[Scale-three counterexample](SierpinskiAdmissibleScales.md#two-inputs-at-scale-h3).

The earlier weight-two tests use divisors of $p+10$ or $p^2+10$
congruent to $4\pmod5$. Their joint exception bound
$O(X(1+\log\log X)^4/(\log X)^3)$ decays faster relative to $X$ than the
bound for an individual prescribed scale. For example, prescribing
$H=2$ here uses $p^2+20$ and yields exponent $7/4$, with denominators
$(prs,2r,2s)$. At $p=5847661$ the earlier tests both miss and the divisor
$92109\equiv-p\pmod{10}$ of $p^2+20$ supplies an $H=2$ solution.
[Weight-two tests](SierpinskiWeightTwoDensity.md).
