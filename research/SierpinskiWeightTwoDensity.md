# How often the two divisor tests solve H2

Let $H(X)$ count primes $p\le X$ with $p>18001$, $p\equiv1\bmod180$, and composite $A=(p+4)/5$ having no divisor congruent to $3\bmod4$. Let $E(X)$ count those H2 primes for which neither $p+10$ nor $p^2+10$ has a divisor congruent to $4\bmod5$. Then

$$
H(X)\asymp\frac{X}{(\log X)^{3/2}},\qquad
E(X)\ll\frac{X(1+\log\log X)^4}{(\log X)^3}.
$$

Both estimates also hold when the counts are restricted to $p\equiv1\bmod278460$. Hence the two divisor tests alone miss a proportion tending to zero within either H2 population. These counts precede the twelve further quotient tests.

## Counting H2 primes

An odd integer $n$ has no divisor congruent to $3\bmod4$ exactly when $n=x^2+y^2$ with coprime coordinates. Apply Theorem 1.1(1) of Fuchs, Hsu, Rickards, Schindler and Stange to $p=5(x^2+y^2)-4$ for the upper bound. For the lower bound use part (2) with shift $-4$, multiplier $725$, form $x^2+y^2$, modulus $13923=9\cdot7\cdot13\cdot17$, and residue $1$. The discriminant is $-4$, the shift is coprime to $725$, their product is even, and $13923$ is coprime to $8\cdot725$ and to $1-(-4)=5$. This gives $\gg X/(\log X)^{3/2}$ distinct primes. [Theorem 1.1](https://arxiv.org/html/2504.20289v1#S1)

For each such odd prime, $n=(p+4)/725$ is an odd primitive norm. All its prime factors are $1\bmod4$, so $A=145n$ is composite with the same prime-factor property. The prime satisfies $p\equiv1\bmod20$, which together with the chosen progression gives $p\equiv1\bmod278460$. Removing primes below the H2 cutoff preserves the lower bound. Each prime in this family has a solution with first denominator $A+5$. [Lean verification](SierpinskiPrimitiveDensity.lean)

## Bounding the exceptions

Put $z=X^{1/100}$. For every prime $13<\ell\le z$ forbid the residue $0$, and also $-4$ if $\ell\equiv3\bmod4$. When $\ell\not\equiv1\bmod5$, further forbid $-10$ and the roots of $a^2\equiv-10\bmod\ell$. The $w_\ell$ forbidden classes are distinct because collisions can occur only at prime divisors of $4,6,10,26$, or $110$.

For each missed prime $p>z$, primality and the H2 head condition exclude the first two residues. Each of $p+10,p^2+10$ has at most two prime factors outside $1\bmod5$, counted with multiplicity. A factor $4\bmod5$ or two factors of equal residue $2$ or $3\bmod5$ would produce a divisor $4\bmod5$. Neither polynomial is divisible by $5$. Let $d$ be the product of sieve primes at which $p$ takes a forbidden residue. Then $d\le z^4$, with at most $3^4$ possible residue classes for $p\bmod d$. [Lean divisor classification](SierpinskiWeightTwo.lean)

The mean of $w_\ell$ over the unit classes modulo $40$ is $1+1/2+3/4+3/4=3$. For each fixed unit class modulo $5$, the symbol $(-10/\ell)=(-2/\ell)(5/\ell)$ takes each sign twice across the four unit classes modulo $8$. Mertens' theorem for fixed progressions gives

$$
\prod_{\substack{13<\ell\le z\\ \ell\nmid d}}(1-w_\ell/\ell)^{-1}\asymp(\log z)^3
$$

uniformly upon omitting at most four factors. Within a fixed progression modulo $d$, the large sieve bounds the surviving count by $4Y/G$, where $Y=\lceil X/d\rceil+1$ and $G$ sums the Euler product's squarefree terms of index $s\le\sqrt Y$. Under the product weights normalized to mass one, each prime $\ell$ occurs with probability $w_\ell/\ell$. The expected $\log s$ is at most $5\log z+O(1)$. Since $\log\sqrt Y\ge0.48\log X$, Markov's inequality retains at least half the mass for large $X$. [Large-sieve inequality, Pomerance and Weingartner, §4, p. 10](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf#page=10)

This gives $O(X/[d(\log X)^3])$ per progression. The sum of $1/d$ over products of at most four distinct sieve primes is $O((1+\log\log X)^4)$. Adding the $O(z)$ small primes proves the bound for $E(X)$. Inclusion gives the same upper bound in the restricted progression.

## A missed prime

At $p=5847661=21\cdot278460+1$, the head is $37\cdot73\cdot433$. The number $p+10=5847671$ is prime, and $p^2+10=47\cdot327343\cdot2222611$ has prime factors congruent to $2,3,1\bmod5$, respectively. Both tests miss. The first denominator $M=A+2=1169535$ nevertheless works. With $k=5M-p=14$, the divisor $25\mid M^2$ satisfies $k\mid5\cdot25+1$. The resulting denominators are $1169535,\ 488513599940,\ 22853350124233116$.

The norm criterion, divisor tests and shifted-norm family are formalized in Lean. The asymptotic estimates above use the cited analytic theorems.
