# A zero-index H2 prime whose first usable scale is 18

The prime $p=854380258641001=1+278460t$ has
$t=3068233350=24150\cdot127049$. Class zero belongs to the 260 surviving
classes modulo $24150$. The prime exceeds $18001$ and is $1\pmod{180}$.
Its head is
$$
\frac{p+4}{5}=2129\cdot80261179769.
$$
Both head factors are prime and $1\pmod4$, so every positive divisor of
the composite head is $1\pmod4$.
[Original H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean#L192)
[The 260 classes](SierpinskiIndex24150.lean)

For positive $H,r,s$, the equation $5Hrs=p(r+s)+H$ gives
$r(5Hs-p)=ps+H>0$ and $s(5Hr-p)=pr+H>0$. Thus $U=5Hr-p$ and
$V=5Hs-p$ are positive, $UV=N_H=p^2+5H^2$, and both are $-p\pmod{5H}$.
Conversely, any such pair gives positive integers $r=(p+U)/(5H)$ and
$s=(p+V)/(5H)$ and recovers the equation by expansion.
[Prior norm transfer](SierpinskiSquarePell.md)

The certificate factors every $N_H$ through $H=18$ and enumerates all
positive divisors, checking both $U$ and $N_H/U$. There is no matching
pair at any of $H=1,\ldots,17$. For example, the divisor residues at
$H=1$ are $\{1,2,3\}\pmod5$ and at $H=2$ they are
$\{1,3,7\}\pmod{10}$, missing the targets $4$ and $9$, respectively.

The direct checks include $H=4,8,12,16$. In general for prime
$p\equiv1\pmod{20}$ and $4\mid H$, $N_H$ is coprime to $10$. Each prime
$q\mid N_H$ satisfies $(q/5)=(-1/q)$ in Legendre symbols. If $q\mid H$,
then $q=p\equiv1\pmod{20}$. Otherwise $-5$ is a square modulo $q$, so the
identity follows by quadratic reciprocity. Multiplying over the prime
factors of $U$ gives $(U/5)=(-1)^{(U-1)/2}$. The required residue of $U$
would force both $U\equiv1\pmod4$ (from $U\equiv4\pmod5$) and
$U\equiv3\pmod4$ (from $U\equiv-p\pmod4$).

At the first usable scale, $H=18$, one pair is
$$
(U,V)=(202705829,3601108216554856762049),\qquad
(r,s)=(9493116237187,40012323010390171145).
$$
Both factors are $89\pmod{90}$. The resulting denominators are
$(prs,18r,18s)$ for $5/p$. This example rules out a uniform bound of
$17$ for the scale test on original H2 inputs, even in class zero modulo
$24150$. The same index already has a decomposition from the earlier
pair table at $(d,m,b)=(6,19,12)$. [Pair table](SierpinskiPairSupport.md)

The search used a small-prime sieve in class zero and GNU `factor` on
the remaining candidates. The standalone verifier checks the complete
factorizations and primality by recursive Lucas certificates with trial
division at the leaves. The same certificates were also checked with
the [project's Lucas verifier](sierpinski_check_adaptive42.py).

```sh
python3 -B research/sierpinski_check_bounded_scale_obstruction.py
```
