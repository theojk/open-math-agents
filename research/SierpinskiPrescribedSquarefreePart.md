# Prescribing the squarefree part of the denominator product

Let $k$ be any fixed positive squarefree integer, $D$ the fundamental discriminant of $\mathbf Q(\sqrt{-5k})$, and $\chi_D$ its quadratic character. Consider primes $p\nmid10k$. Say that $p$ realizes $k$ when $5/p=1/X+1/Y+1/Z$ with positive integers $X,Y,Z$ and squarefree part of $pXYZ$ equal to $k$.

**Theorem.** If $k\equiv3\bmod8$ and $\chi_D(p)=+1$, then $p$ cannot realize $k$. Among all other primes $p\le x$, for every fixed $B>0$ the number that fail to realize $k$ is
\[
O_{k,B}\!\left(\frac{x}{(\log x)^B}\right).
\]
This is an absolute bound over primes, so it holds on the original H2 primes as well. The exceptional set can contain individual primes. In particular this does not prove H2. The bounds concern each fixed $k,B$ separately.

## The divisor test, including multiples of five

Set $S(t)=\prod_{\ell^e\parallel t}\ell^{\lceil e/2\rceil}$ and $m=5S(t)$ for any positive $t$ coprime to $p$. A decomposition with defect $t=5XY-p(X+Y)$ exists exactly when $p^2+5t$ has a positive divisor $g\equiv-p\bmod m$. Indeed $g=5X-p$ and $h=5Y-p$ are positive and have this product. From $tZ=pXY$ one gets $t\mid XY$ and then $t\mid X+Y$. Therefore $t\mid X^2$ and $S(t)\mid X$, giving the required congruence for $g$. Conversely $h=(p^2+5t)/g\equiv-p\bmod m$ because $S(t)\mid t$ and $\gcd(p,m)=1$. Both $X=(p+g)/5$ and $Y=(p+h)/5$ are multiples of $S(t)$, so $Z=pXY/t$ is integral. The defect identity gives the claimed sum. The argument also works when $5\mid t$.

For every decomposition $tZ^2=pXYZ$. Thus $p$ realizes $k$ precisely when some decomposition has defect $ks^2$, $s>0$. This equivalence itself does not require $\gcd(p,s)=1$.

## The impossible classes

Suppose $k\equiv3\bmod8$ and $\chi_D(p)=1$. Then $D=-5k/\gcd(5,k)^2$ is $1\bmod8$ and $|D|\mid5k$. Suppose a solution has $t=ks^2$. Since $k$ is squarefree and coprime to $p$, reduction at each prime of $k$ gives $k\mid X,Y$: their product and sum both vanish at that prime. Thus $g\equiv-p\bmod5k$, so $\chi_D(g)=-1$.

On the other hand every prime $q\mid p^2+5ks^2$ has $\chi_D(q)=1$. The prime $2$ has character $+1$. Primes of $5k$ cannot occur. For $q\mid s$ the only possibility is $q=p$, already of character $+1$. At the remaining primes $-5k$ is a nonzero square modulo $q$. Hence no divisor can have character $-1$, which rules out every $s$. For $k=3$ this gives the [elementary obstruction modulo 15](SierpinskiDefectSquareClasses.md).

## Finding divisors in all other classes

Use parameters $v$ odd and coprime to $10k$. For $t=ks^2$ one has $S(t)=ks$.

* For even $k$ take $s=v$. The conductor $|D|$ has 2-part $8$, and $5ks$ has 2-part $2$.
* For $k\equiv1\bmod4$ take $s=2v$. The conductor has 2-part $4$, and $5ks$ has 2-part $2$.
* For $k\equiv3\bmod4$ take $s=v$. The conductor is odd and divides $5k$. If $\chi_D(p)=-1$, take a prime divisor $g=q$ with $q\equiv-p\bmod m$. If $k\equiv7\bmod8$ and $\chi_D(p)=1$, take $g=2q$ with $q\equiv-p/2\bmod m$, where $2$ is inverted modulo the odd $m$. Here $D\equiv5\bmod8$, $\chi_D(2)=-1$, and $p^2+5kv^2\equiv4\bmod8$.

In the first two cases use $g=q\equiv-p\bmod m$. Among all lifts of the required class to units modulo $L=\operatorname{lcm}(m,|D|)$, half have character $+1$, since the conductor does not divide $m$. In the third case the indicated class of $q$ already has character $+1$. In the $2q$ construction, the additional divisor $2$ is always available. In every case, for the allowed prime classes, the set of eligible prime residues $q$ has proportion at least $1/(2\varphi(m))$ among the units modulo $L$. At each such odd $q\nmid5k s$ there are two distinct, nonzero roots of $p^2=-5t\bmod q$. Either root provides the required divisor. [Quadratic characters and conductor](https://virtualmath1.stanford.edu/~conrad/248APage/handouts/quadchar.pdf)

## The exceptional count

Choose finitely many distinct $v$ as above, hence distinct $t$. Split the input primes into residue classes modulo the least common multiple of $|D|$, $10k$ and all their $m$. Discard the finitely many primes dividing this common modulus. Within each allowed class the auxiliary prime classes just constructed are fixed. Sieve integers in $[1,x]$ against the two root residues for each eligible $t$ at $q$. Omit the finite set of primes dividing any $10ks$ or any $5(t-t')$ with $t\ne t'$. Then roots from different $t$ cannot coincide at the same $q$. The sum of the sieve exponents is at least
\[
\sum_v 1/\varphi(5ks).
\]
This partial sum can exceed any prescribed $B$, since $\varphi(5ks)\le5ks$, and $v$ coprime to $10k$ have divergent harmonic sum. The sieve needs no primality or head conditions on the counted integers once the eligible classes have been fixed.

For precision, if $J$ parameters have been chosen, omit $q\le2J+1$ and use $z=x^{1/(100(J+1))}$. The weight $w(q)$ is at most $2J$. By Mertens' theorem for the fixed progressions, the full Selberg denominator $\prod_{q\le z}(1-w(q)/q)^{-1}$ is $\gg_{k,J}(\log z)^{\sum_v1/\varphi(5ks)}$ for this fixed choice. Under the corresponding Euler-product probability the mean of $\log d$ is at most $2J\log z+O_{k,J}(1)$, so a positive fraction remains for $d\le\sqrt{x}$. The large sieve bounds the number of missed integers in each class by a constant times $x$ divided by this truncated denominator. Summing over the fixed classes proves the theorem. [Large-sieve form and truncation](SierpinskiFixedScaleDensity.md#upper-bound-for-missed-primes)

For example, all but $O_B(x/(\log x)^B)$ primes can realize each of $k=1,2,5,7$ simultaneously by a finite union bound on failures. Each realization uses its own triple. At $k=3$, every prime $p\equiv1\bmod15$ is excluded, including all original H2 primes. The analytic theorem is a written proof; the companion Lean files and exact checkers cover the specific claims named in the project status.
