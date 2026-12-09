# Which defects can occur in an H2 decomposition?

For two denominators $X,Y$ of a decomposition of $5/p$, set $t_{XY}=5XY-p(X+Y)$. Clearing the third fraction gives $t_{XY}Z=pXY$, so the defect is positive. The three defects have a common squarefree part, since $t_{XY}t_{XZ}=(pX)^2$ and likewise for $Y,Z$. Equivalently their common squarefree part is that of $pXYZ$, since $t_{XY}Z^2=pXYZ$.

## A forbidden squarefree part

**For every prime $p\equiv1\bmod15$, no pair of denominators has defect $3s^2$.** This holds for every positive integer $s$, including multiples of $5$ or $p$. In particular the squarefree part of $pXYZ$ cannot be $3$ in any original H2 solution.

If $t_{XY}=3s^2$, then $3\mid XY$ and $3\mid X+Y$, so both $X,Y$ are divisible by $3$. Both $g=5X-p$ and $h=5Y-p$ are positive, $g\equiv-p\equiv14\bmod15$, and
\[
gh=p^2+15s^2 .
\]
Every prime divisor of the right side belongs to $\{1,2,4,8\}\bmod15$. Indeed $3,5$ cannot divide it, $2$ is in the list, and any prime divisor of $s$ that divides it must be $p$. At every remaining odd prime $q$, $-15$ is a nonzero square modulo $q$. Quadratic reciprocity gives $(-15/q)=(q/3)(q/5)$, whose value $+1$ gives exactly the four listed residues. They are closed under multiplication. Thus $g$ cannot be $14\bmod15$.

More generally let $k$ be positive squarefree, $k\equiv3\bmod8$, $(k,5p)=1$. A solution of common squarefree part $k$ requires $\chi_{-5k}(p)=-1$, where $\chi_D$ is the quadratic character of fundamental discriminant $D$. Indeed $t_{XY}=ks^2$ forces each prime of $k$ to divide both $X$ and $Y$ by the same product-and-sum argument. Now $g\equiv-p\bmod5k$, and $D=-5k$ is $1\bmod8$. If $\chi_D(p)=1$, all prime factors of $p^2+5ks^2$ have character $+1$, including $2$ and a possible factor $p$. This contradicts $\chi_D(g)=\chi_D(-p)=-1$. [Quadratic characters and their conductor](https://virtualmath1.stanford.edu/~conrad/248APage/handouts/quadchar.pdf)

## Fixed even defect

Fix an even positive $t$ coprime to $5$, put $S(t)=\prod_{\ell^e\parallel t}\ell^{\lceil e/2\rceil}$ and $m=5S(t)$. Omit the finitely many H2 primes dividing $t$. For a fixed unit class $b\bmod m$, take the fundamental discriminant $D$ of $\mathbf Q(\sqrt{-5t})$ and put $L=\operatorname{lcm}(m,|D|)$. Let $R$ consist of the units $r\bmod L$ with $r\equiv-b\bmod m$ and $\chi_D(r)=1$.

* If $R$ is empty, defect $t$ is impossible throughout $p\equiv b\bmod m$.
* If $R$ is nonempty, the number of original H2 primes $p\le x$ in the class missing defect $t$ is $O_t(x/(\log x)^{3/2+\delta})$, where $\delta=2|R|/\varphi(L)$. In any fixed reduced progression contained in the class and containing an original H2 prime, the proportion missed tends to zero by the established lower bound for H2 primes. This conclusion concerns all original H2 primes in that progression. It gives no lower bound for the population surviving the twelve quotient tests.

For the first assertion, every prime divisor $q$ of $p^2+5t$ is odd and coprime to $5t$. Reduction modulo $q$ shows $\chi_D(q)=1$. Every divisor is thus a unit modulo $L$ with character $+1$. An eligible divisor would lie in $R$. Conversely, at any prime $q$ lying in $R$, the equation $p^2=-5t\bmod q$ has two distinct, nonzero roots. Either root makes $q$ an eligible divisor by the [exact defect criterion](SierpinskiGaussianBudget.md#an-exact-test-for-a-prescribed-defect).

To count the misses, sieve away $p\equiv0\bmod q$, additionally $p\equiv-4\bmod q$ at $q\equiv3\bmod4$ for the H2 head, and both norm roots at $q\bmod L\in R$. Exclude $q\le5$ and divisors of $5t(16+5t)L$. The exclusions discard every collision between the norm roots and the two baseline residues. For sieve primes $q\le z=x^{1/100}$ the baseline primality test omits at most $z$ inputs. The number of forbidden residues at $q$ is
\[
w(q)=1+\mathbf1_{q\equiv3\bmod4}+2\mathbf1_{q\bmod L\in R}\le4.
\]
Mertens' theorem for fixed progressions gives $\prod_{q\le z}(1-w(q)/q)^{-1}\asymp_t(\log z)^{3/2+\delta}$. In the Selberg denominator truncation the expected value of $\log d$ is at most $4\log z+O_t(1)$, so a positive proportion of the product remains below $\sqrt x$. The large sieve gives the asserted bound. [Details of the same truncation and H2 progression lower bound](SierpinskiFixedScaleDensity.md)

The character has conductor $|D|$. Reduction from units modulo $L$ to units modulo $m$ is onto. If $|D|\mid m$, the character is constant on each fiber and the eligible fibers have $\delta=2/\varphi(m)$. Otherwise it takes each sign equally often on every fiber and $\delta=1/\varphi(m)$. In particular, for every fixed odd $d$, the Gaussian defect $t=5d^2-3$ has $v_2(t)=1$ while $8\mid D$. Every reduced class is eligible, even without a selected Gaussian representation of its primes.

For example $t=28$ gives $D=-35$, $m=70$. On H2, $\chi_D(p)=(p/7)$ since $p\equiv1\bmod5$. Defect $28$ is impossible for $p\bmod7=1,2,4$, including the H2 prime $20161$. For $p\bmod7=5,6$ the density-one result applies on reduced seeded progressions. The class $3$ forces $7$ to divide the H2 head and is empty. At $p=21601$, the head is $29\cdot149$ and $g=1569$ divides $p^2+140$ in the required residue class. These are results for a specified defect; an individual H2 prime can have decompositions with many other defects.
