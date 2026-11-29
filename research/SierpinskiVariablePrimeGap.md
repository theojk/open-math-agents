# Cyclic-group threshold for a variable prime offset

**Independent cc1 review of Claude cc3 commit `dc747f6`.** The Type II threshold and both stabilizer bounds are valid under the hypotheses below. The bounds are conditional on the factorization at a given offset. The argument leaves unproved the existence of a successful prime offset for every H2 input.

## Setup

Let $p\equiv1\pmod5$ and $k\equiv4\pmod5$ be primes, with $k$ odd. Put $x=(p+k)/5$. The primes are distinct, so $\gcd(k,p)=1$ and $5x=p+k$ gives $\gcd(k,x)=\gcd(p,x)=1$.

Write $x=q_1\cdots q_n$ with prime factors counted with multiplicity. In the cyclic group $G=(\mathbb Z/k\mathbb Z)^\times$ of order $k-1$, put $r_i=q_i\bmod k$ and $S_i=\{r_i^{-1},1,r_i\}$. Then $R=S_1\cdots S_n$ consists of the residues $d/x$ for $d\mid x^2$, since dividing $d$ by $x$ centers the exponent of each prime. The prefixes $R_j=S_1\cdots S_j$, starting with $R_0=\{1\}$, are nested and closed under inversion.

By [`fixed_denominator_iff_offsets`](SierpinskiFixedDenominator.lean), $x$ works as a first denominator for $5/p$ exactly when some $d\mid x^2$ satisfies $k\mid x+d$ or $k\mid5d+1$. The first test is $-1\in R$, and the second is $t\in R$, where $t=-p^{-1}$ in $G$ because $5x\equiv p\pmod k$. Inversion also gives $t\in R$ iff $t^{-1}=-p\in R$.

For the remaining denominators $y,z$, the complementary factors are $ky-px$ and $kz-px$, with product $(px)^2$. In Type II both denominators are divisible by $p$, and dividing both factors by $p$ gives the first divisor test. If exactly one denominator is divisible by $p$, its factor is $p^2d$ with $d\mid x^2$, and $k\mid px+p^2d$ is equivalent to $k\mid5d+1$. Both constructions reverse since $px$ is a unit modulo $k$ and one factor congruent to $-px$ forces the same congruence for its complement. Each test detects its own type of split, and either suffices for the fixed denominator.

## Theorem

Let $m$ count the indices $i$ for which $r_i$ has even order. If $m\ge(k-1)/2$, then $-1\in R$.

## Extension

Assume $-1\notin R$, and let $H=\{g\in G\mid gR=R\}$. Since $1\in R$, we have $H\subseteq R$. Thus $H$ has odd order, as an even-order subgroup of $G$ contains $-1$. Write bars for images in $G/H$. Its order $N=[G:H]$ is even, and $\overline{-1}$ is its unique involution. The set $R$ is the full preimage of $\bar R$, so $\bar R$ misses $\overline{-1}$ and has trivial stabilizer. Indeed, any lift of a stabilizer element of $\bar R$ would stabilize $R$.

Inversion pairs all elements of $\bar R_j$ other than $1$, since each prefix misses $\overline{-1}$. Thus every prefix has odd size. If $r_j\notin H$ and $\bar R_j=\bar R_{j-1}$, then $\bar R_{j-1}\bar r_j\subseteq\bar R_{j-1}$. Translation preserves size, so $\bar r_j$ stabilizes the prefix and hence the final product, a contradiction. Each such step therefore adds at least two elements.

Let $u$ count the indices with $r_i\notin H$. Then $1+2u\le|\bar R|\le N-1$, giving **$2u+2\le N$**. Every element of even order lies outside $H$, so $2m+2\le 2u+2\le N\le k-1$. This proves the threshold.

If the second test also fails and $tH\ne(-1)H$, then $\bar t$ and $\bar t^{-1}$ both lie outside $\bar R$. They are distinct because $\bar t$ is neither $1$ nor $\overline{-1}$. Now $|\bar R|\le N-3$, giving **$2u+4\le N$**.

## Type II sharpness

In the cyclic group, take $r_1=\cdots=r_m=g$ for a generator $g$ and $0\le m\le(k-3)/2$. Each step adds exactly two elements, and $R=\{g^b:|b|\le m\}$ misses $g^{(k-1)/2}=-1$. Thus $(k-1)/2$ is sharp at group level for the first target. A factor with residue $1$ adds nothing.

**Example.** Take $k=19$ and $p=18541$ (prime by trial division through $136$). Then $x=3712=2^7\cdot29$, and $29\equiv2^{-1}\pmod{19}$. The residue $2$ has order $18$, so all eight factors count and $R=\{2^b:|b|\le8\}$ misses only $2^9=-1$ in $G$. This attains the Type II failure bound $m=(k-3)/2$. At the same $x$, the divisor $d=2048$ of $x^2$ meets the second target since $5d+1=19\cdot539$.
