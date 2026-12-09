# An exact finite test for a specified squarefree part

Fix a positive squarefree $k$ and prime $p\nmid10k$. The fraction $5/p$ has a positive three-denominator decomposition with squarefree part of $pXYZ$ equal to $k$ **if and only if** for some integer
\[
1\le n\le\left\lfloor\sqrt{3p/(5k)}\right\rfloor
\]
one of the integers $5kn^2+1$ and $p^2+5kn^2$ has a positive divisor $g\equiv-p\bmod5kn$. The bound can be sharpened to $\lfloor\sqrt{2(p+1)/(5k)}\rfloor$.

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

## Exclusions on the existing residual progression

For $p\equiv1\bmod278460$, the conductor obstruction excludes at least the eight squarefree parts $3,35,51,91,195,595,1547,3315$ for every solution. These are exactly the squarefree $k\equiv3\bmod8$ whose associated $|D|=5k/\gcd(5,k)^2$ divides $278460$. They can be enumerated by multiplying subsets of the odd prime factors of $5\cdot278460$ and checking those two conditions. [Obstruction theorem](SierpinskiPrescribedSquarefreePart.md#the-impossible-classes)

Universal coverage of the original H2 primes by squarefree part $2$ is an open step. The finite test permits exhaustive searches for an H2 prime missing that particular squarefree part. Such a miss would eliminate the proposed universal route and would allow decompositions of other squarefree parts.
