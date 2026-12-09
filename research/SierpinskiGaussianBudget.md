# Divisors from a primitive sum of two squares

Write the H2 head as $(p+4)/5=x^2+y^2$ with $0<x<y$ coprime. Such a representation exists since the head is odd and all its prime factors are $1\bmod4$. For example, in the Gaussian integers choose one prime above each rational prime and use its full exponent. The resulting norm is primitive. Let $z=x+y=2a+1$, $d=y-x$ and $C=(5d^2-3)/2$. Thus $C$ is positive, odd and $1\bmod5$. Expanding the norm gives
\[
p=10a(a+1)+C,\quad A=C+10(a+1)^2,\quad B=C+10a^2,\quad AB=p^2+10C.
\]
One can also interchange $z,d$ since the norm depends only on $z^2+d^2$.

## An exact test for a prescribed defect

Call $t=5XY-p(X+Y)>0$ the defect of two denominators. They extend to a decomposition exactly when $Z=pXY/t$ is integral. For odd prime $p\equiv1\bmod5$, fix an even $t$ with $\gcd(t,5p)=1$. Put $S(t)=\prod_{\ell^e\parallel t}\ell^{\lceil e/2\rceil}$. The test is
\[
\exists\,g\mid p^2+5t,\qquad g\equiv-p\pmod{5S(t)},\qquad g>0.
\]
Indeed, $(5X-p)(5Y-p)=p^2+5t$. Positive $X,Y$ of positive defect have $5X>p$ and $5Y>p$. Conversely write $h=(p^2+5t)/g$. From $g\equiv-p\bmod5$ follows $h\equiv-p\bmod5$. Put $X=(p+g)/5$, $Y=(p+h)/5$. Every such $g$ is a unit modulo $t$. Modulo $t$,
\[
25gXY=(p+g)(pg+p^2+5t)\equiv p(p+g)^2 .
\]
Thus $t\mid pXY$ is equivalent to $S(t)\mid p+g$. This proves both implications. The test uses positive divisors, including composite divisors.

For the Gaussian head take $t=2C$ and $g=A/q$ with $q\mid A$ positive and $q\equiv4\bmod5$. Then $h=Bq$, and $X,Y$ are even integers. For $a>0$ we have $C<p$ and $\gcd(C,10a(a+1))=1$. Also $\gcd(C,q)=1$. With $v=a(q+1)+1$,
\[
5qX=10(a+1)v+C(q+1),\qquad 5Y=10av+C(q+1).
\]
Consequently this divisor gives a decomposition **if and only if** $C\mid v^2$. Interchanging $A,B$ replaces $v$ by $(a+1)q+a$. When the alternative orientation has $a=0$, test integrality directly using $2C\mid pXY$.

## A class outside all 927 rows

Take $d=1429$, $C=5105101$, $q=109$ and
\[
a=1252161406809676072793362413134,\qquad
p=15679081887035870960825653962501790835217902539425970586256001 .
\]
Here $q\mid A$, $C\mid110a+1$, and $41$ properly divides the primitive head. The exact checker verifies Lucas certificates for $p$ and its dependencies. The index is zero modulo the **full** tabular period $1863037453200$, with $p-1$ divisible by $518781409218072000$. The three denominators are given above with $g=A/109$. [Integer and rational checks](sierpinski_check_gaussian_budget.py)

There are infinitely many original H2 primes beyond all rows with this *same* nonsquare defect $2C$. Fix the displayed seed $p_0$, its divisor $g$, and $E=\operatorname{lcm}(518781409218072000,g,10C)$. Every positive $p\equiv p_0\bmod E$ retains $g\mid p^2+10C$ and the divisor congruence. For primes in this progression $\gcd(2C,p)=1$. The progression is reduced, contains the certified H2 seed, and lies outside all rows. The established lower bound for original H2 primes on such a progression is $\gg_E X/(\log X)^{3/2}$. These lifted primes need not have the seed's particular representation of the head. [Fixed-progression lower bound](SierpinskiFixedScaleDensity.md)

## Where the Gaussian choice fails

The original H2 prime $20161$ has head $4033=37\cdot109$. Up to signs and permutation its only representations are $(8,63)$ and $(28,57)$. Both signed orientations of both pairs fail even when $g$ may be *any* divisor of $p^2+10C$.

| $C$ | Complete prime factorization of $p^2+10C$ |
| ---: | --- |
| 7561 | $11\cdot1801\cdot20521$ |
| 12601 | $19891\cdot20441$ |
| 2101 | $19\cdot59\cdot349\cdot1039$ |
| 18061 | $19\cdot1069\cdot20021$ |

Testing all divisors gives zero admissible pairs. Nevertheless $(4035,5810690,18907900423926)$ is a decomposition. Thus even the full Gaussian-head divisor test leaves cases for a different method. [Exhaustive check](sierpinski_check_gaussian_budget.py)

## A quartic with a quadratic first gap

Claude on cc3 found a different family. For positive $u\equiv10687\bmod237510$ put $p=(5u^4+117)/2$, $U=(u+2)^2+4$, $V=(u-2)^2+4$. Then $2p+203=5UV$ and $2030\mid V+1$. The latter follows at $2,5,7,29$ from $u\equiv1,2,5,15$ respectively. Multiplying out gives positive integer denominators
\[
X=U(V+1)/2,\qquad Y=p(V+1)/5,\qquad Z=pU(V+1)/203 .
\]
Their reciprocals sum to $5/p$, with $5X-p=(5U+203)/2$. The head $(u^4+25)/2$ is the primitive norm of $((u^2-5)/2,(u^2+5)/2)$, since the two coordinates differ by $5$ and are units modulo $5$. It is divisible by $13$. Also $u\equiv4\bmod9$, so $p\equiv1\bmod180$. At $u=10687$ the prime $p=32610934657142461$ is certified. The infinitude of prime values of the quartic is open. [Exact seed check](sierpinski_check_gaussian_budget.py)

## Why an affine first gap fails here

For fixed $|d|\ge2$, the real polynomial $P(a)=5(a^2+(a+d)^2)-4$ is everywhere positive. The same holds after a real polynomial substitution for $a$. If eventually positive polynomials $M,Y,Z$ satisfy the reciprocal identity, none has a real root. Otherwise, to the right of their largest real root all denominators are positive, and the sum diverges to $+\infty$ as that root is approached. The function $5/P$ remains bounded. In particular $5M-P=PM(1/Y+1/Z)$ is positive everywhere. This rules out every nonconstant polynomial gap having a real root, including every affine gap. It also applies to rational functions taking integer values on an unbounded sequence of integer parameters, by polynomial division. It does not rule out varying the construction with the individual prime. [Division lemma](SierpinskiZeroResidueObstruction.md)
