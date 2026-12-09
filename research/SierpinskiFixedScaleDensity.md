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

- $0\pmod q$, by primality;
- $-4\pmod q$ when $q\equiv3\pmod4$, since otherwise $q\mid A$;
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
denominator, give each $d\mid P_z$ probability $g_c(d)/G_c^*$.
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

## Relative density

The established lower bound $\gg X/(\log X)^{3/2}$ holds for original
H2 and for its restriction to $p\equiv1\pmod{278460}$. In either
population the missed proportion is $O_H((\log X)^{-2/\varphi(D)})$.
For any fixed nonempty finite set $S$ of scales with $4\nmid H$ for every
$H\in S$, the union bound shows that all scales in $S$ work simultaneously
on a relative density-one subset. Taking $K+1$ distinct scales shows
that the number of usable scales exceeds any fixed $K$ on a subset of
relative density one. [H2 lower bound](SierpinskiWeightTwoDensity.md#counting-h2-primes)

These are density statements. Universal coverage at a fixed scale can
fail, as it does at $H=3$ and $p=5847661$. The twelve-neutral subset is
outside the scope of the density conclusions. The earlier weight-two
test uses divisors of $p+10$ or $p^2+10$ congruent to $4\pmod5$.
It gives a stronger bound on the number missed by that pair of tests,
$O(X(1+\log\log X)^4/(\log X)^3)$, whereas the result here prescribes
each scale $H$ in the norm $p^2+5H^2$. [Scale-three counterexample](SierpinskiAdmissibleScales.md#two-inputs-at-scale-h3),
[weight-two tests](SierpinskiWeightTwoDensity.md).
