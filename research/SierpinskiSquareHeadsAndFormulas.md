# Square heads and limits of fixed formulas

Put $p=5u^2-4$. For an original H2 prime of this shape the head $(p+4)/5$ is $u^2$ and all prime factors of $u$ are $1\bmod4$.

## Four classes at scale two

Write $U=5(u-1)^2+1$, $V=5(u+1)^2+1$. Then $UV=p^2+20$. For odd $u$ both factors are $1\bmod10$. If $u\equiv10,13\bmod21$, then $7\mid U$ and $3\mid V$. The complementary factors $3U/7$ and $7V/3$ are both $9\bmod10$. At $u\equiv8,11\bmod21$ the roles of $U,V$ reverse.

With the first orientation put $r=(5u^2-3u-1)/7$ and $s=(5u^2+7u+3)/3$. In the other orientation switch the signs of the linear terms in the two numerators. These are positive integers and $10rs=p(r+s)+2$. Hence the three denominators are $2r,2s,prs$. The polynomial verification applies throughout all four progressions, including even $u$ with $p>0$. [Four formulas and official decomposition](SierpinskiMixedSquareHead.lean)

One certified example is $u=76864347569861280001$, $p=29540639636702198302319635691890612800001$. Both are prime, $u\equiv13\bmod21$, and $p\equiv1\bmod T$ with $T=518781409218072000$, the full earlier table period in the prime variable. It avoids all 927 rows. The earlier offset-nine test also succeeds because $349\mid(p+9)/10$ and $349\not\equiv1\bmod9$. [Lucas certificates and denominator checks](sierpinski_check_dual_core.py)

## Claude's divisor of the linear form

Claude on cc3 found the following identity. Choose integers $f\ge1,e,\beta$ and put $L=u+\beta$, $A=fu+e$, $s=f\beta+e$ and $D=4f^2-5e^2$. The equation
\[
f^2p+5sA+D=5fLA
\]
gives denominators $LA/f,\;pfL/(5s),\;pfLA/D$ whenever these are positive integers. At $f=3,e=2$ it suffices that $3u-2$ has a positive divisor $s$ coprime to 5 with $720\mid3u+s-2$. Indeed, $L=(3u+s-2)/3$ is a multiple of 240, $s\mid3L$ and $\gcd(s,3)=1$, so $s\mid L$. This verifies integrality and positivity for $u>1$.

For $s=719$ take $u=172560t+172321$ with $t\ge0$. Equivalently, $u+239=172560(t+1)$. The three denominators are
\[
57520(t+1)(3u+2),\qquad 144p(t+1),\qquad 32355p(t+1)(3u+2).
\]
This includes infinitely many integer inputs $u\equiv1\bmod T$ since $\gcd(T,719)=1$ and $240\mid T$. A certified example has $u=26474452875216650304001$, $p=3504483275210335810761523671299868628583040001$ and $t=153421725053411278$. Both $u$ and $p$ are prime. This input also avoids all 927 rows, while $137\mid(p+9)/10$ supplies an earlier offset-nine hit. Infinitude of prime values of the quadratic on either family is open. [Polynomial proof in Lean](SierpinskiSquareHead719.lean) and [exact certificates](sierpinski_check_dual_core.py)

## What the Pell orbit misses

Taking $(f,e)$ from the positive Pell units gives $D=4$ or $16$. Put $A=fu+e$, $B=fu-e$. The identity is $5AB-f^2p=D$. More generally, allowing **any** positive integer $s$, put $T'=B+s$ and test whether all three positive numbers
\[
T'A/f^2,\qquad pT'/(5s),\qquad pT'A/D
\]
are integers. Their reciprocal sum is then $5/p$. This permits more candidates than the original congruence condition on $\beta$. At the original H2 prime $p=26641$, with square head $73^2$, **every** such candidate fails for both defects. There is nevertheless a square-product solution with denominators $5370,799230,4768739$.

Here is a finite certificate. Integrality of the middle denominator implies $s\mid pB$, so $T'\le(p+1)B$. Put $d=\gcd(f,e)$. From integrality of the first denominator and $\gcd(f/d,A/d)=1$ we get $(f/d)^2\mid T'$. Also $d^2\mid D$, so $d\le4$. Since $|e|<f$, these inequalities give $f\le16(p+1)(u+1)$. Write $e=\pm2v$, giving $f^2-5v^2=C$ for $C=1,4$. When $v^2\ge16C$, the inverse unit sends $(f,v)$ to $(9f-20v,9v-4f)$ with positive first coordinate and strictly smaller nonnegative second coordinate. Reversing from the seeds with $v^2<16C$ enumerates all possibilities. The effective bound $(f/d)^2\le(p+1)B$ leaves 42 signed parameter pairs. All 632 positive divisors across the corresponding $pB$ were tested. The [standalone checker](sierpinski_check_square_head_orbit.py) verifies the two primes, the completeness bounds and the alternative denominators.

## A conditional separation from all finite test prefixes

Assume Schinzel's hypothesis H. For every fixed $N,J\ge1$ there are infinitely many square-head original H2 primes solved by Claude's positive-divisor construction which simultaneously avoid the 927 rows, satisfy all twelve neutral quotient conditions, miss both offset-29 tests, miss both earlier $pXYZ=2w^2$ tests at every $j\le J$, and miss all three square-product tests at every $n\le N$. The two prefix bounds are prescribed before the primes are chosen.

The quartic $P_j(u)=(5u^2-4)^2+10j^2$ is irreducible over $\mathbb Q$ for every positive integer $j$. There are no real linear factors. The discriminant as a quadratic in $u^2$ is $-1000j^2$, ruling out two even quadratic factors. Otherwise reflection $u\mapsto-u$ interchanges the monic quadratic factors after dividing by 25. This would give $P_j=(5u^2+A)^2-B^2u^2$, where $A^2=16+10j^2$ and $B^2=10(A+4)$. A rational number whose square is integral is an integer. Thus $B=10v$, $A=10v^2-4$, and $v\ne0$. Substitution gives $(j/v)^2=10v^2-8$. This would be an integer square congruent to 2 modulo 5.

Use $p=5u^2-4$ in the prime-tuple construction of the [first-index proof](SierpinskiDualCore.md#how-far-can-the-first-successful-test-move). Prescribe primes $u,p$ and all the normalized forms there that enforce the specified finite misses, omitting the forced hit at $N$ and including both tests *at* $N$. Replace the composite head by $u^2$. Replace $(p^2+20)/21$ by the two prescribed primes $U$ and $V/21$ from the first section. Each normalized form is $G(u)/G(1)$ with $G\in\mathbb Z[u]$, after cancelling any constant content.

All the needed polynomials are irreducible. The older mixed tests use $P_j$ above. For $p^2+5=25u^4-40u^2+21$, the same reflection argument would require a rational square root of 21, and the discriminant in $u^2$ is negative. The affine tests of the new criterion give $5u^2+5n^2-4$ and $25n^2u^2-20n^2+1$; the former is positive definite, while $20n^2-1$ is 3 modulo 4. The third test needs $p+g$ only for $g>4$ with $g\equiv4\bmod5$, where it is positive definite. Among the old affine forms, those having real roots reduce, up to constants, to $5u^2-4,4u^2-3,9u^2-7,14u^2-11,25u^2-19,100u^2-79,29u^2-23$. None has a rational root. The remaining quadratics, including $U,V$, have negative discriminant.

Take $B_0$ divisible by $T$, 240, every $G(1)$ times every required residue modulus for that form, the moduli of all small-index tests, all leading coefficients and every prime through the sum of degrees. Choose by Dirichlet a prime $q\equiv-1\bmod720$ coprime to $B_0$ and avoiding all numerator values at $u=2/3$ after clearing denominators. These evaluations are all nonzero: $p(2/3)=-16/9$ is not a root of any listed affine numerator; the other required forms either have no real roots or are $u$ itself. Impose $u\equiv1\bmod B_0^2$ and $u\equiv2/3\bmod q$. The latter forces $q\mid3u-2$ and $720\mid3u+q-2$, as required by Claude's formula.

All normalized forms equal 1 modulo every prime of $B_0$ and satisfy their target congruences. They are nonzero at $q$, and at every other prime their total number of roots is less than that prime. Remove duplicated normalized forms. Hypothesis H gives infinitely many simultaneous prime values. For the two endpoints of each affine test, divisors then reduce modulo the target to divisors of $1+5n^2$ or $1+10j^2$. A divisor equal to $-1$ and its complementary divisor would have product at least $(5n-1)^2$ or $(10j-1)^2$ respectively, which is too large. For a literal $g>4$ the complementary sum bound is $1+(1+g)/5<g$. At $g=4$ both factors of the head are $1\bmod4$. The offset-29 tests reduce to divisors of 36 missing the residue 23. The two factors $U,V/21$ are each 1 modulo 5, giving neutrality of their product. This verifies all the stated misses without an assertion about indices beyond the prescribed bounds.

## Why finitely many rational formulas miss H2

Let $F(t)$ be a real polynomial with rational coefficients, $F(1)=1$, and $F(t)>0$ on the whole real ray $t\ge1$. For any finite list of triples of rational functions over $\mathbb Q$, there is a modulus $D$ such that throughout $t\equiv1\bmod D$, $t>1$, none of those triples gives three positive integer denominators for $5/F(t)$. The modulus can be made divisible by any prescribed integer.

First, if a rational function takes integer values at unbounded positive integer arguments, it is a polynomial. Divide numerator by denominator in $\mathbb Q[t]$. The polynomial part takes values in $d^{-1}\mathbb Z$ for some fixed $d$, and the proper remainder tends to zero. At large integer-valued inputs the remainder must vanish, hence vanishes identically. A triple that works infinitely often must also give a rational-function identity after denominators are cleared. All three polynomials then have positive values for sufficiently large real $t$.

In fact they are positive on the **whole ray**. Otherwise choose the largest real zero $t_0\ge1$ among the three denominators. Immediately to its right all denominators are positive. At least one reciprocal tends to positive infinity as $t$ decreases to $t_0$, whereas $5/F(t)$ stays bounded. Thus there is no such zero. In particular, formulas with two vanishing denominators at $1$ cannot evade the argument by cancellation.

The [Lean interval theorem](SierpinskiContinuousObstruction.lean) proves the positivity and nonintegrality step for arbitrary continuous functions satisfying the cleared fraction equation. It applies the intermediate value theorem to $\min(X,Y,Z)-F/10$: in the positive region one always has $\min(X,Y,Z)\ge F/5$, making a zero of that auxiliary function impossible. The progression and prime-counting conclusions below use the written arithmetic arguments.

Take a common denominator $d$ for all polynomial coefficients of the surviving triples. For integer $t\equiv1\bmod d$, a polynomial differs from its value at 1 by an integer. If the triple were integral, its three values at 1 would therefore be positive integers. Their reciprocals sum to at most 3, whereas $5/F(1)=5$. All other triples only succeed at finitely many inputs. Enlarge $D$ beyond all exceptional inputs and take it divisible by $d$ and the prescribed modulus.

Applied to $F(t)=t$, this proves an **unconditional** obstruction on the original H2 primes. Choose $T\mid D$. The arbitrary-index-modulus lower bound gives $\gg_D x/(\log x)^{3/2}$ H2 primes $p\le x$ with $p\equiv1\bmod D$. They all evade the fixed formulas and the 927 rows. By the multiplicity estimate with $A=2$, deleting $O(x/(\log x)^2)$ exceptions leaves primes with at least $b\log x$ distinct square-product decompositions. The construction can use a divisor that varies with the input. It cannot be replaced by a finite list of rational functions of $p$. [Index-modulus lower bound](SierpinskiZeroSquareFactors.md#prime-subfamily-for-arbitrary-index-moduli) and [multiplicity estimate](SierpinskiDualCore.md#counting-distinct-decompositions)

For $F(t)=5t^2-4$ the same obstruction applies unconditionally to integer parameters $u$, even allowing rational functions of $u$ itself. **Under Schinzel's hypothesis H** it misses infinitely many square-head H2 primes: enlarge $D$ by $T$ and 6, and make $u=1+Dv$ and $5u^2-4$ simultaneously prime. Both polynomials are irreducible over $\mathbb Q$. At primes dividing $D$ both values are 1. Every other prime exceeds the total degree three, and both leading coefficients are units since $5\mid T$. The head is the square of a prime $1\bmod4$. The weaker single-polynomial Bunyakovsky conjecture also suffices for square heads with unrestricted $u$. Choose $u=1+(2Dv)^2$ so that every odd prime factor of $u$ is $1\bmod4$ and $u\equiv1\bmod D$. Writing $z=2Dv$, the corresponding prime candidate is $5z^4+10z^2+1$. Its reciprocal polynomial $z^4+10z^2+5$ is Eisenstein at 5, and the linear rescaling preserves irreducibility over the rationals. The value at $v=0$ is 1, so there is no fixed prime divisor. Prime values would therefore give original H2 primes in the same evading class. This variant does not prescribe primality of $u$.

Claude independently reviewed the rational-function obstruction. Related restrictions for polynomial congruence formulas for $4/n$ appear in [Elsholtz and Tao](https://arxiv.org/abs/1107.1010).
