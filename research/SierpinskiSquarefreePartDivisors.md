# An exact finite test for a specified squarefree part

Fix a positive squarefree $k$ and prime $p\nmid10k$. The fraction $5/p$ has a positive three-denominator decomposition with squarefree part of $pXYZ$ equal to $k$ **if and only if** for some integer
\[
1\le n\le\left\lfloor\sqrt{3p/(5k)}\right\rfloor
\]
one of the integers $5kn^2+1$ and $p^2+5kn^2$ has a positive divisor $g\equiv-p\bmod5kn$. The bound can be sharpened to $\lfloor\sqrt{2(p+1)/(5k)}\rfloor$.

The constructive direction for the first polynomial and its application to the official H2 remainder were checked in Lean 4.33.1 with `--trust=0`. Both theorems use only `propext`, `Classical.choice` and `Quot.sound`. The two-polynomial equivalence and its index bounds are written proofs. [Construction](SierpinskiFixedCoreLinear.lean) and [official reduction](SierpinskiCoreTwoReduction.lean)

## From a decomposition to a divisor

Choose a least denominator $X\le3p/5$. The three defects have squarefree part $k$, and every prime of $k$ divides each denominator by the product-and-sum argument. Write $X=kx$. Let the two defects involving $X$ be $ks^2,kr^2$. Their product is $(pX)^2$, hence $rs=px$. Since $x<p$ and $p$ is prime, after interchanging the other denominators we may write $r=pa$, $s=b$, $ab=x$.

Set $g=5X-p>0$. It is coprime to $pxk$ by $X=kx$, $x<p$ and $p\nmid5k$. The defect involving $b$ gives
\[
gY=pX+kb^2=kb(pa+b).
\]
Thus $u=(pa+b)/g$ is a positive integer. The denominators are $X=kab$, $Y=kbu$, $Z=kpau$, with the formula for $Z$ following from the other defect. Since $g=5kab-p$,
\[
5ka(pa+b)=p(5ka^2+1)+g .
\]
It follows that $g\mid5ka^2+1$ and $g\equiv-p\bmod5ka$. Also $g$ divides $p^2+5kb^2$ by the defect identity, and $g\equiv-p\bmod5kb$. Choose the smaller of $a,b$ as the test parameter. Its square is at most $ab=X/k$.

For the sharper bound, $gu=pa+b$ implies $b(5kau-1)=p(a+u)$. Since $b<p$, $p\mid5kau-1$, giving $Z=kpau\ge p(p+1)/5$. Therefore $2/X\ge1/X+1/Y=5/p-1/Z\ge5/(p+1)$ and $X\le2(p+1)/5$.

For H2 at $k=2$, cc1 obtained the smaller cutoff $n^2\le(19p+1)/180$. Write $d=(5ka^2+1)/g$. Direct substitution gives $db=a+u$ and $5kau=pd+1$. Here $a\le u$ because $X\le Y$. With $n=\min(a,b)$, the inequality $(a-n)(u-n)\ge0$ gives $au\ge(d-1)n^2$. In H2, $p\equiv1\bmod10$, so $d\equiv9\bmod10$. Also $3\nmid d$, since otherwise $u\equiv-a\bmod3$ and $au\equiv1\bmod3$, which would give $a^2\equiv-1\bmod3$. Thus $d\ge19$. Now $n^2\le(pd+1)/(10(d-1))\le(19p+1)/180$.

The first polynomial has the form in Pomerance and Weingartner's Type I criterion, with their $m=5$ and $d=k$. Here we fix its squarefree multiplier, pair it with the second polynomial, and bound the index required for their union. [Pomerance and Weingartner, Proposition 2.1 and Corollary 2.2](https://arxiv.org/html/2511.16817v1#S2)

## From a divisor to a decomposition

For the first integer put $b=(p+g)/(5kn)$ and $u=(pn+b)/g$. The latter is integral since $5kn(pn+b)=p(5kn^2+1)+g$ and $\gcd(g,5kn)=1$. Direct expansion gives the denominators $(knb,kbu,kpnu)$ and $pXYZ=k(kpnbu)^2$.

For the second integer put $t=kn^2$ and use the [defect divisor test](SierpinskiPrescribedSquarefreePart.md#the-divisor-test-including-multiples-of-five). Here $n<p$, $p\nmid t$, and $S(t)=kn$, as $k$ is squarefree. The resulting $Z=pXY/t$ satisfies $pXYZ=k(nZ)^2$. Either construction is valid without the upper bound on $n$ whenever the stated divisibility and coprimality conditions hold.

## No finite list of the first tests covers H2

Fix $k=2$. For $p\equiv1\bmod10a$ an eligible divisor $g$ of $10a^2+1$ would satisfy $g\equiv-1\bmod10a$. Its positive complementary divisor would also be $-1\bmod10a$. Their product would be at least $(10a-1)^2>10a^2+1$. Thus such an $a$ always fails. The same argument holds with $10$ replaced by $5k$ for every positive $k$.

In particular, for every $A$ there are infinitely many original H2 primes that realize squarefree part $2$ but for which **every** first-polynomial witness has $a>A$. Take the input progression $p\equiv1$ modulo $10\operatorname{lcm}(1,\ldots,A)$ and the full historical table period. The existing index-modulus theorem supplies $\gg_A x/(\log x)^{3/2}$ H2 primes there. The prescribed-squarefree-part theorem removes only $O_A(x/(\log x)^2)$ exceptions to realizability. These primes are outside all 927 rows as well. A proof along this route must allow the first-polynomial index to vary without a fixed bound. [Index-modulus lower bound](SierpinskiZeroSquareFactors.md#prime-subfamily-for-arbitrary-index-moduli) and [squarefree-part theorem](SierpinskiPrescribedSquarefreePart.md)

## Squarefree part two through one billion

All 288498 original H2 primes $p\le10^9$ have an explicit decomposition with squarefree part $2$. The first successful $n$ was at most $814$. The maximum was reached at $p=146084041$, with divisor $120623059$ of $p^2+10\cdot814^2$. The scan tests the smaller integer first for each $n$; it supplied the witness for 1862 primes, and the second integer for the remaining 286636. These are counts under this test order.

A first enumeration checked primality and factored $(p+4)/5$ with FLINT. An independent enumeration sieved the indices $p=180j+1$, marking composite primes and checking the head $36j+1$. A head containing a prime $3\bmod4$ must contain at least two such prime factors counted with multiplicity. One is at most the square root of the head, so the sieve detects it. The two sorted lists were compared element by element and agreed. Their SHA-256 digest, using four bytes per prime in big-endian order, is `4de6e2cf84f9990151b7c4c5c2ee5e15095f1c5a88c56634771bf1b6c857fbc9`. For every returned triple the checker verifies $5XYZ=p(XY+XZ+YZ)$ and $pXYZ=2w^2$ by exact multiplication. Run the checker with Python and python-flint, using its default bound. [Reproducible scan](sierpinski_check_prescribed_two.py)

At $p=19801$ five different triples realize the following five squarefree parts. Each row uses $g$ dividing $p^2+5ks^2$.

| $k$ | $s$ | $g$ |
| ---: | ---: | ---: |
| 1 | 2 | 89 |
| 2 | 1 | 19 |
| 5 | 38 | 149 |
| 7 | 1 | 9 |
| 15 | 1 | 74 |

The last two rows illustrate a composite divisor and an even divisor in the congruence test. [Exact five-witness check](sierpinski_check_gaussian_budget.py)

## The remaining progression through one trillion

For $p\equiv1\bmod278460$ there are 189850 original H2 primes up to $10^{12}$. Every one admits squarefree part $2$. To reproduce the check, run the same script with `--limit 1000000000000 --step 278460`. For each first-branch divisor, solve the linear congruence for the input index once, then check the actual triple at every prime it covers. With $n\le12000$ this supplies 187920 witnesses. Trying small divisors of the second polynomial supplies another 1821. The full paired search supplies the remaining 109. The resulting three fractions and the squarefree-part identity were checked individually at every input.

A second run enumerated primes and factored their heads directly with FLINT, limited the first-branch table to $n\le2400$, and used a larger ceiling for small divisors. It obtained 179787, 9642 and 421 witnesses at those stages. Both methods give the same prime-list digest `9310e435a1c23dbea2577711ff24137c1ef8cbd5651d821b9e5945d0845bd1a1`, using eight big-endian bytes per prime. These counts describe the whole stated progression satisfying H2. No twelve-quotient or offset-29 neutrality was required. [Exact checker](sierpinski_check_prescribed_two.py)

## Possible first indices on the full historical progression

Take $k=2$ and $p\equiv1\bmod518781409218072000$. A multiple of four can never be a successful index in either test. In fact, $g\equiv-p\bmod10n$ would give $\chi_{-40}(g)=-1$ when $4\mid n$. Both tested numbers are odd; every odd prime factor has character $+1$ because $-10$ is a nonzero square at that prime. In the second polynomial a prime factor dividing $n$ must be $p$, which has character $+1$ too.

**Assuming Schinzel's hypothesis H**, every $N\ge1$ with $4\nmid N$ is the first successful paired index for infinitely many original H2 primes in this progression. The simultaneous prime-values step below is conditional. [Statement of the hypothesis and related fixed-scale spectrum](SierpinskiLeastScaleSpectrum.md)

For $1\le j<N$ write $c_j=10j^2+1$, and put $T=518781409218072000$. Let $B$ be the product of $T$, $10N$, all $10j c_j$ for $j<N$ and all primes at most $2N+5$, and take $M=B^2$. Hence $M/c_j$ is divisible by every prime of $M$ and by $10j$.

Choose a large prime $q\equiv-1\bmod10N$ with $\chi_{-40}(q)=1$. Such a reduced class exists because the conductor $40$ does not divide $10N$. Dirichlet's theorem lets us avoid divisors of $M(16+10N^2)\prod_{j<N}10(N^2-j^2)$. Pick a root $\beta^2\equiv-10N^2\bmod q$; it is neither $0$ nor $-4$. Choose a distinct large prime $r\equiv1\bmod4$ not dividing $qM\prod_{j<N}(16+10j^2)$.

By CRT take $P_0>0$ with $P_0\equiv1\bmod M$, $P_0\equiv\beta\bmod q$ and $P_0\equiv-4+5r\bmod r^2$. In the input variable $v$ set $P=P_0+Mqr^2v$ and consider the integer polynomials
\[
P,\qquad F=(P+4)/(5r),\qquad Q_j=(P^2+10j^2)/c_j\quad(1\le j<N).
\]
They have positive leading coefficients. The linear forms are distinct and the quadratics are irreducible over $\mathbf Q$ since they have no real roots. Distinct $j$ give nonproportional quadratics. They have no fixed prime divisor of their product. At a prime of $M$, $P$ and all $Q_j$ are $1$, and $rF=(P+4)/5$ is $1$, since $5\operatorname{rad}(M)\mid M$. At $q$ the choice of $\beta$ and the excluded differences keep all forms nonzero. At $r$ the specified lift makes $F=1$ and the other exclusions keep the remaining forms nonzero. At every other prime the polynomials have full degree and the sum of their degrees is $2N$, smaller than that prime. This also gives primitivity.

Hypothesis H supplies infinitely many $v$ for which all the forms are prime. Then $F\equiv1\bmod4$, so the composite head $rF$ has only factors $1\bmod4$. Take $P$ large enough that $Q_j>c_j$ and $P>18001$. At $j<N$ the first branch fails by the complementary-divisor bound. In the second, every divisor of $c_jQ_j$ is a divisor of $c_j$, optionally multiplied by $Q_j\equiv1\bmod10j$. Thus it also misses the target $-1\bmod10j$. At $N$, the divisor $q\mid P^2+10N^2$ satisfies $q\equiv-P\bmod10N$. Hence $N$ is the exact first index. Setting $N=1$ uses the same construction with an empty list of quadratics.

Concrete H2 primes $p=1+Tj$ attain first indices $1,2,3,5$ at $j=1,126,78,54$ respectively. At $j=54$, $p=28014196097775888001$ and $g=391914449$ first works at $n=5$. The checker verifies the prime and its head, factors the earlier test integers fully, and checks both identities for each returned triple. [Examples and factorization checks](sierpinski_check_prescribed_two.py)

The first index $N=1$ occurs infinitely often **unconditionally**. The [62-digit H2 seed](SierpinskiGaussianBudget.md#a-class-outside-all-927-rows) satisfies $379\mid p_0^2+10$ and $379\equiv-p_0\bmod10$. Every prime $p\equiv p_0\bmod\operatorname{lcm}(T,379)$ retains this divisor and the zero index for the historical rows. This reduced progression contains $\gg x/(\log x)^{3/2}$ original H2 primes by the [fixed-progression lower bound](SierpinskiFixedScaleDensity.md). [Exact check](sierpinski_check_gaussian_budget.py)

## Exclusions on the existing residual progression

For $p\equiv1\bmod278460$, the conductor obstruction excludes at least the eight squarefree parts $3,35,51,91,195,595,1547,3315$ for every solution. These are exactly the squarefree $k\equiv3\bmod8$ whose associated $|D|=5k/\gcd(5,k)^2$ divides $278460$. They can be enumerated by multiplying subsets of the odd prime factors of $5\cdot278460$ and checking those two conditions. [Obstruction theorem](SierpinskiPrescribedSquarefreePart.md#the-impossible-classes)

The H2 hypotheses matter in nearby examples. The prime $7561\equiv1\bmod180$ has head $17\cdot89$ and falls below the official threshold $18001$. It has exactly 32 sorted decompositions, none of squarefree part $2$. The prime $24841$ exceeds the threshold but its head $4969$ is prime. It has 81 sorted decompositions and also misses squarefree part $2$. An independent [standard-library checker](sierpinski_check_gaussian_budget.py) enumerates every least denominator $p/5<X\le3p/5$ and all positive factor pairs of $(pX)^2=(hY-pX)(hZ-pX)$ for $h=5X-p$.

Universal coverage of the original H2 primes by squarefree part $2$ is an open step. The finite test permits exhaustive searches for an H2 prime missing that particular squarefree part. Such a miss would eliminate the proposed universal route and would allow decompositions of other squarefree parts.
