# Complementary factors at the first denominator

Let $p>0$, $p+4=5tB$, and $B+1=js$, with positive integer factors. If $(2j)^2\equiv1\pmod{k}$ for $k=5t+4$, then $k\mid pj+s$. Writing $L=(pj+s)/k$ gives

$$
\frac5p=\frac1{tjs}+\frac1{tsL}+\frac1{ptjL}.
$$

Indeed, $5tjs=p+k$ and $(pj+s)+kj=s(5tj^2+1)$. The first denominator is $A+t$ for $A=(p+4)/5$. If $B$ is odd, setting $j=(B+1)/2$ shows that $k\mid B(B+2)$ suffices. More general divisors $j$ can use different square roots of one at different prime powers dividing $k$. For $p=402349005103501$, the choice $t=97$, $j=82$, $s=10116897287$ uses $164\equiv-1\pmod3$ and $164\equiv1\pmod{163}$, with $k=489$. This prime passes the twelve quotient tests and the further residual conditions. [Lean construction](SierpinskiHeadComplement.lean) and [primality and residual certificates](sierpinski_further_residual_example.py).

## Families of H2 primes

Fix a finite set $S$ of positive odd shifts and put $m=\operatorname{lcm}(13923,\,5r+4\ (r\in S))$. Take any $t>1$ coprime to $m$ whose prime factors are all $1\bmod4$. Such $t$ can be arbitrarily large. Then for some $c_{S,t}>0$ and all sufficiently large $X$, at least $c_{S,t}X/(\log X)^{3/2}$ distinct H2 primes $p\le X$ have a decomposition with first denominator $A+t$. For each $r\in S$, the specific divisor $4r$ fails the earlier test $(5r+4)\mid p(A+r)+4r$. The assertion concerns these specified divisors. An offset can have other divisors that give a decomposition.

To see this, put $k=5t+4$. By Dirichlet's theorem choose a prime $j$ with $2j\equiv1\pmod k$, coprime to $10tm$. Fix the class $\ell\bmod mj$ defined by $\ell\equiv1\bmod m$ and $\ell\equiv-k\bmod j$. Apply the shifted-form prime theorem to

$$
p=5t(u^2+v^2)-4,\qquad \gcd(u,v)=1,\qquad p\equiv\ell\pmod{mj}.
$$

The primitive form has leading coefficient $1$ and discriminant $-4$. The shift $-4$ is coprime to $5t$ and their product is even. The modulus $mj$ is coprime to $8\cdot5t$. Both $\ell$ and $\ell+4$ are units modulo $mj$, since their respective residues are $1,5$ modulo $m$ and $-k,-5t$ modulo $j$. Part (2) of the theorem gives the stated lower bound before imposing the fixed H2 cutoff. [Fuchs, Hsu, Rickards, Schindler and Stange, Theorem 1.1](https://arxiv.org/pdf/2504.20289#page=1).

For all sufficiently large primes counted here, $B=u^2+v^2>1$ is odd. An odd prime $3\bmod4$ dividing $B$ would divide both coordinates, so $A=tB$ is composite and all its divisors are $1\bmod4$. Thus $p\equiv1\bmod20$. Together with $p\equiv1\bmod13923$ this gives $p\equiv1\bmod278460$. Also $5t(B+1)=p+k\equiv0\bmod j$, giving the required divisor $j\mid B+1$. Finally, for each old shift $r$ put $k_r=5r+4$. We have $p\equiv A\equiv1\bmod k_r$ and

$$
p(A+r)+4r=A(p+5r)\equiv-3\pmod{k_r}.
$$

Every $k_r$ exceeds $3$. This rules out the old divisor simultaneously for every $r\in S$. The count applies to the parent H2 class, before the twelve quotient tests.

## How often the formula works at $t=1$

In the parent H2 class, $p\equiv1\bmod180$. Write $A+1=2N$ where $N=(p+9)/10\equiv1\bmod9$. At $t=1$ the square test asks for a divisor $j\mid2N$ congruent to $4$ or $5\bmod9$. It fails exactly when every prime factor of $N$ is $1$ or $8\bmod9$. Indeed, a prime factor in class $4$ or $5$ gives $j$ directly, and a prime factor in class $2$ or $7$ gives $j$ after doubling. When the factors are all in the subgroup $\{1,-1\}$, a divisor of $2N$ reduces to $\pm1$ or $\pm2$.

The number of H2 primes up to $X$ missed by this single formula is $O(X/(\log X)^{13/6})$. For each sieve prime $\ell>11$ exclude $p\equiv0\bmod\ell$ by primality, exclude $p\equiv-4$ if $\ell\equiv3\bmod4$ by the head condition, and exclude $p\equiv-9$ if $\ell\equiv2,4,5,7\bmod9$ by the preceding criterion. These residues are distinct and their mean number over the reduced classes modulo $36$ is $1+1/2+4/6=13/6$. Sieve primes up to $z=X^{1/100}$ and count possible $p\le z$ separately. Mertens' theorem in fixed progressions gives the unrestricted large-sieve denominator product of order $(\log z)^{13/6}$. Under the normalized product weights, the expectation of the logarithm of a squarefree index is at most $3\log z+O(1)$. Thus the terms of index at most $\sqrt X$ retain at least half the mass, giving the bound. The H2 lower bound then shows that $A+1$ with this formula covers relative density one. The prime in the first section demonstrates that other choices of $t$ reach beyond the twelve quotient tests. [H2 lower bound and sieve argument](SierpinskiWeightTwoDensity.md) and [large-sieve inequality, §4](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf#page=10).
