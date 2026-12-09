# Which scale can be the first one that works?

A scale $h>0$ works for $p$ if positive integers $r,s$ satisfy
$5hrs=p(r+s)+h$. They give the denominators $(prs,hr,hs)$.
The [parity obstruction](SierpinskiTypeINormParity.lean) rules out
$4\mid h$ for original H2 primes. At the
[certified H2 prime with least scale 18](SierpinskiBoundedScaleObstruction.md)
every smaller scale fails.

**Conditional theorem.** Assume Schinzel's hypothesis H. For every
$h_0>0$ with $4\nmid h_0$ and every positive integer $m$ there are
infinitely many original H2 primes $p\equiv1\bmod m$ whose *least*
working scale is exactly $h_0$.

If $h_0\ge3$, these primes may simultaneously be required to satisfy
the twelve quotient tests, `FurtherResidual`, and to miss both
normal-form branches and the literal first denominator $(p+k)/5$
at every offset $k$ in any prescribed finite set of positive integers
$k\equiv4\bmod5$. In particular, $m$ can enforce the zero-index
class outside all 927 historical rows. The resulting primes still have
three explicit unit fractions at $h_0$.

Hypothesis H supplies simultaneous prime values of a finite family of
nonconstant irreducible integral polynomials with positive leading
coefficients when no prime divides their product at every input.
The construction and local checks below are unconditional. The
infinitude assertion uses this unproved hypothesis. [Statement of
hypothesis H, Pollack, Conjecture 1.25](https://www.pollack-math.net/NABDofficial.pdf#page=41).

## Keeping every smaller scale out

For $h<h_0$ put $c_h=1+5h^2$. No divisor of $c_h$ is $-1\bmod5h$.
Indeed, its complementary divisor would also be $-1$, because
$c_h\equiv1\bmod5h$. Both would be at least $5h-1$, whereas
$(5h-1)^2-c_h=10h(2h-1)>0$.

Write $p=1+Mn$, taking $M$ divisible by $m,180,25,5h_0$ and
by every $5h c_h$ for $1\le h<h_0$. Then
$$
N_h(n)=\frac{p^2+5h^2}{c_h}
=1+\frac{2M}{c_h}n+\frac{M^2}{c_h}n^2
\equiv1\bmod5h.
$$
Require $N_h$ to be prime. Every divisor of $p^2+5h^2=c_hN_h$ is
congruent modulo $5h$ to a divisor of $c_h$, including if $N_h$
divides $c_h$. A working scale would require a divisor
$U=5hr-p\equiv-p\equiv-1\bmod5h$: positivity follows from
$Us=pr+h$, and $U(5hs-p)=p^2+5h^2$. Thus $h$ fails. This is also the unit-weight specialization of the
[existing Lean obstruction for a neutral quadratic cofactor](SierpinskiFixedWeightObstruction.lean).

## A scale that does work

Choose a prime $u\equiv9\bmod20$, $u\equiv-1\bmod5h_0$, outside the
finite exceptional set specified below. The congruences are compatible
since $5\gcd(4,h_0)$ divides 10, and Dirichlet's theorem applies.
Quadratic reciprocity gives $(-5/u)=1$. Fix either root $\rho$ of
$\rho^2=-5h_0^2\bmod u$ and impose $p\equiv\rho\bmod u$.
Since $p\equiv1\bmod5h_0$, both $u$ and $v=(p^2+5h_0^2)/u$
are $-p\bmod5h_0$. This gives
$r=(p+u)/(5h_0)$ and $s=(p+v)/(5h_0)$ for every positive $p$ in the
resulting progression. [Factor-pair construction](SierpinskiSquarePellArithmetic.lean).

## Optional tests in the stronger conclusion

Enlarge the set of offsets to include $4,9,14,29$. For each offset
include $k(k+1)$ among the divisors of $M$, and add the two linear forms
$$
Q^-_k=(p+k)/(k+1),\qquad Q^+_k=(kp+1)/(k+1)
$$
to the prime list, except for $Q^-_4=(p+4)/5$, which is handled below.
They are $1\bmod k$. For $L=(k+1)/5$, either numerator divided by
five is $LQ$. A prime $Q\equiv1\bmod k$ contributes only unit residue 1.
Any two factors $r,s$ with $rs\mid LQ$ consequently have residues coming
from $r',s'$ with $r's'\mid L$. But $0<r'+s'\le L+1<k$, excluding
the normal form at $k$. The same argument applies when *every* prime
factor of $Q$ is $1\bmod k$. For the literal first denominator $LQ$,
$p\equiv1\bmod k$ makes both divisor targets equal to $-L\bmod k$.
No divisor of $L^2$ reaches this residue: both it and its complement
would be at least $k-L=4L-1>L$. Every divisor of $(LQ)^2$ is
congruent to a divisor of $L^2$.
[Fixed-denominator equivalence](SierpinskiFixedDenominator.lean).

Add $(p+c)/(c+1)$ and $(cp+1)/(c+1)$ at $c=5,20$ as prime
forms congruent to $1\bmod5$ by taking $5(c+1)\mid M$. The two
quadratic quotients in `TwelveQuotientsNeutral` are $N_1,N_2$,
already on the list since $h_0\ge3$. The denominator-15 tests at
offset 14 only require $1\bmod7$ and receive $1\bmod14$. Require
$430\mid M$. The residual conditions involving 25 and 430 follow
from $p\equiv1\bmod25,430$; every divisor of $Q^+_{29}$ is
$1\bmod29$. The original $k=4$ head will be a product of two
primes $1\bmod4$.
[Twelve quotients](SierpinskiTwelveQuotients.lean) and
[three further conditions](SierpinskiOffset29Residual.lean).

## Checking every prime in hypothesis H

Take $u$ coprime to $M$, all displayed denominators, and $2\cdot5h_0$.
Exclude prime divisors of $16+5h_0^2$ and of $5(h_0^2-h^2)$ for
each $h<h_0$. For each added linear numerator $A p+B$ exclude primes
dividing $B^2+5h_0^2 A^2$. This finite list ensures that substituting
$p=\rho$ leaves every linear numerator, $p+4$, and every smaller-scale
norm nonzero modulo $u$.

Choose a prime $a\equiv1\bmod4$ coprime to $Mu$ and to all nonzero
numerator values at $p=-4$, omitting the head $p+4$. All the other
values there are nonzero: the quadratic numerators are $16+5h^2$,
and among the prescribed linear numerators only $p+4$ vanishes there.
Take $p\equiv-4\bmod a$ by CRT simultaneously with
$p\equiv\rho\bmod u$, giving $n=n_*+au\,t$.
Require $B=(p+4)/(5a)$ and $p$ themselves to be prime. Since
$B\equiv1\bmod4$, the head $aB$ is composite and has only divisors
$1\bmod4$.

At a prime $\ell\nmid au$, choose $t$ so that $n\equiv0\bmod\ell$.
Every normalized polynomial is then $1\bmod\ell$ apart from $B$,
which is $a^{-1}\bmod\ell$. This applies even at primes dividing $M$
or the normalizing denominators: the normalized polynomials are
integral in $n$ and have constant term 1, and $aB=1+(M/5)n$.
At $u$ every value is nonzero by construction. At $a$, all forms
except $B$ are already nonzero, and the slope of $B$ in $t$ is
$(M/5)u$, a unit at $a$. Thus no prime is a fixed divisor of the product.

All linear forms have positive slope. Each quadratic has negative
discriminant and stays irreducible over $\mathbb Q$ after the nonconstant
affine substitution. The local check makes every polynomial primitive.
Remove duplicates. Hypothesis H gives infinitely many simultaneous
prime values, and discarding $p\le18001$ completes the proof.

The [earlier finite-shift construction](SierpinskiHeadComplementDensity.md#limits-on-the-first-denominator)
used linear prime forms for finitely many literal first denominators.
Here the normalized quadratic prime values also prescribe the first
working scale. The [density-one theorem](SierpinskiFixedScaleDensity.md)
describes typical H2 primes at one fixed scale; the result above describes
possible exceptional sequences. Neither conclusion covers every H2 prime.


For $h_0=19$ and offsets $4,9,\ldots,44$, a
[standalone certificate](sierpinski_check_least_scale_tuple.py) finds
$a=53$, $u=569$ and $\rho=195$. It checks 41 primitive irreducible
forms with total degree 59. Every prime at most 59 admits a parameter
where all forms are nonzero. For larger primes the nonzero product
over the residue field has degree at most 59, so cannot vanish
everywhere. The check establishes admissibility; simultaneous primality
for this tuple is the step supplied by hypothesis H. cc1 and Claude on
cc3 independently reviewed the general proof, including the finite
exceptions when the auxiliary primes are chosen.
