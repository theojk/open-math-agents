# How often a prescribed first denominator works

Fix distinct primes $k_1,\ldots,k_s\equiv19\pmod{20}$. For primes $p\equiv1\pmod5$ put $M_i=(p+k_i)/5$. The number of $p\le X$ for which **none** of the $M_i$ can begin a three-term decomposition of $5/p$ is
$$
 O_{k_1,\ldots,k_s}\bigl(X/(\log X)^{1+s/2}\bigr).
$$
If either normal-form branch is allowed at each of the same gaps, the bound is $O_{k_1,\ldots,k_s}(X/(\log X)^{1+s})$. For the literal first-denominator result, all the candidates lie within the fixed distance $\max k_i/5$ of $p/5$. Choosing $s=2A$ in advance gives exponent $1+A$ for any prescribed positive integer $A$. The constants depend on the chosen list. Dirichlet's theorem supplies arbitrarily many such primes.

## The group obstruction

For an odd prime $k$ and $n>0$ coprime to $k$, let $G=(\mathbb Z/k)^\times$ and let $S$ consist of the residues $d/n$ for $d\mid n^2$. For every occurrence of a prime $q$ in $n$ one multiplies the current set by $\{q^{-1},1,q\}$, starting at $\{1\}$. This realizes exactly $S$. The condition $-1\in S$ is the centered divisor test. [Exact divisor equivalence](SierpinskiCenteredDivisor.lean).

Suppose $-1\notin S$. Its stabilizer $J=\{g:gS=S\}$ has odd order, since an even-order subgroup of the cyclic group $G$ contains $-1$ and $1\in S$. In $G/J$ the final image has trivial stabilizer and misses the nontrivial involution $-J$. Indeed $S$ is a union of $J$-cosets. Each partial image is symmetric, contains the identity and misses the involution. Its cardinality is therefore odd. Each prime occurrence outside $J$ increases this cardinality by at least two. Equality of successive sets would give invariance under the prime's residue at that step and, by commutativity, at the final step. The final cardinality is at most $[G:J]-1$. Thus
$$
 \#\{q\text{ in } n\text{ counted with multiplicity}:q\bmod k\notin J\}
 \le ([G:J]-2)/2. \tag{1}
$$

For $k\equiv19\pmod{20}$ the odd-order subgroup $H$ of largest size has index two. If $J=H$, every prime factor of $n$ belongs to $H$. If $J$ is smaller, (1) permits a bounded number of exceptions but the fraction of forbidden prime classes increases from $1/2$ to $1-|J|/(k-1)>1/2$.

For $p>\max k_i$ the two integers $n=(p+k)/5,(kp+1)/5$ are positive and coprime to $k$. On the first, a centered hit gives $d\mid n^2$ with $k\mid n+d$, hence an actual split beginning with $1/n$. On either, the centered hit supplies $r,s>0$ with $rs\mid n$ and $k\mid r+s$, giving the corresponding prime normal-form split. [First denominator](SierpinskiFixedDenominator.lean), [normal form](SierpinskiPrimeNormalForm.lean).

## Counting the remaining primes

Here is the upper-bound sieve argument, including its use with the bounded exceptions in (1). Choose one stabilizer $J_f$ for each selected linear numerator $f(p)$, using either only $p+k$ or both $p+k,kp+1$ at each gap. Discard finitely many sieve primes dividing any leading coefficient, denominator or pairwise resultant, and all sufficiently small primes. The polynomials $p$ and these distinct linear forms have distinct rational roots, so all the retained root classes are distinct. At each remaining prime $\ell$ forbid zero (primality) and the one root of each $f$ for which $\ell\bmod k\notin J_f$. If $w(\ell)$ is the number of forbidden residues, its mean over reduced classes modulo the product of the $k$'s is
$$
 \kappa=1+\sum_f(1-|J_f|/(k_f-1)).
$$
Mertens' theorem in fixed arithmetic progressions gives $\prod_{\ell\le z}(1-w(\ell)/\ell)^{-1}\asymp(\log z)^\kappa$ after the finite exclusions. Linearity of this calculation also permits multiple forms using the same modulus.

Let $B$ be the sum of the bounds in (1), and let $W$ bound $w(\ell)$. Choose $z=X^{1/(100(B+W+1))}$. The inputs $p\le z$ contribute $O(z)$. For each other exceptional $p$, mark the distinct retained primes up to $z$ that divide an inadmissible $f(p)$, and call their product $b$. There are at most $B$, so $b\le z^B$. As each marked prime is assigned to one of finitely many forms, there are $O(1)$ choices of a residue mod $b$ for fixed $b$. On that progression, length $N\asymp X/b$, all unmarked primes forbid the stated $w(\ell)$ classes. Removing the marked primes from the Euler product costs a bounded factor, uniformly in $b$.

For clarity, put $g(a)=\prod_{\ell\mid a}w(\ell)/(\ell-w(\ell))$ on squarefree products of unmarked sieve primes. Normalize these weights to a probability by dividing by the full Euler product. The mean of $\log a$ is $\sum_{\ell\le z}(w(\ell)/\ell)\log\ell\le(W+o(1))\log z$. Thus at least half the Euler product remains on $a\le\sqrt N$ for large $X$. The arithmetic large sieve on the progression, with level $\lfloor\sqrt N\rfloor$, bounds the surviving count by $O(N/(\log X)^\kappa)$. Summing $1/b$ over at most $B$ prime factors costs $O((1+\log\log X)^B)$. [Large-sieve form used here, Pomerance and Weingartner, §4](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf#page=10).

If every $J_f$ has index two then $B=0$. Otherwise $\kappa$ exceeds $1+\#\{f\}/2$ by a fixed positive amount, absorbing every fixed power of $1+\log\log X$. There are finitely many stabilizer tuples. This proves both bounds.

For any fixed distinct primes $k\equiv4\pmod5$, write $2^{a_k}$ for the exact power of two dividing $k-1$. The same proof gives
$$
 O\!\left(\frac{X(1+\log\log X)^{\sum_f(2^{a_{k_f}-1}-1)}}
 {(\log X)^{\,1+\sum_f(1-2^{-a_{k_f}})}}\right).
$$
Here the displayed logarithmic losses come from tuples in which every stabilizer is the full odd-order subgroup. Smaller stabilizers again give a power saving in $\log X$. All sets of gaps are fixed as $X$ tends to infinity.

## A sharper bound from the factor 2

For $k\equiv19\pmod{40}$ both numerators divided by 5 are even for every odd $p$. The quadratic character of 2 modulo $k$ is $-1$, so the index-two stabilizer, which would allow zero nonsquares, is impossible. Let $r$ be the smallest prime divisor of $(k-1)/2$. The stabilizer now has index at least $2r$. In the index-$2r$ case at most $r-1$ occurrences fall outside it, and one is the mandatory factor 2. That occurrence can be discarded before marking any sieve primes. Larger indices strictly increase the dimension. Thus each selected form at such a gap contributes at least $1-1/(2r)$ to the sieve dimension and a factor of at most $(1+\log\log X)^{r-2}$ to the bound at that dimension.

At 59 the only possible stabilizer is trivial since $(59-1)/2=29$ is prime. For $p\equiv1\pmod{60}$, both $(p+59)/5$ and $(59p+1)/5$ are multiples of 12. Start the group calculation with the occurrences $2,2,3$. They already give 15 residues, explicitly
$
\{1,2,3,4,5,6,10,12,15,20,21,30,31,40,45\}\pmod{59}.
$
There are at most $(57-15)/2=21$ further prime occurrences outside $1\bmod59$ in each failing quotient. In particular, on this progression failure of the prescribed first denominator $(p+59)/5$ has count $O(X(1+\log\log X)^{21}/(\log X)^{1+57/58})$. The two-branch bound uses exponent $1+2(57/58)$ and loss power 42.

## The project's twelve tests together with gaps 19 and 29

Restrict now to primes $p\equiv1\pmod{278460}$. Count those passing the twelve neutrality conditions and missing **both** the reciprocal centered test and the literal first denominator at **each** of 19 and 29. Their count up to $X$ is
$$
 O\!\left(X(1+\log\log X)^{12}/(\log X)^{94/7}\right).
$$

The twelve tests require prime divisors of their respective quotients to be $1$ modulo $4,9,7$ or $5$. Together with primality of $p$, the mean number of forbidden roots is as follows. [Exact twelve quotients](SierpinskiTwelveQuotients.lean).

| Source | Mean forbidden roots |
|---|---:|
| $p$ prime | $1$ |
| $p+4,4p+1$ modulo 4 | $1$ |
| $p+9,9p+1$ modulo 9 | $5/3$ |
| $p+14,14p+1$ modulo 7 | $5/3$ |
| $p+5,5p+1,p+20,20p+1$ modulo 5 | $3$ |
| $p^2+5,p^2+20$ modulo 5 | $3/2$ |

For the quadratic row each form has two roots when $(-5/\ell)=1$. Among the eight reduced classes mod 20, precisely $3,7,9$ give this splitting and are different from 1 mod 5. Thus each quadratic contributes $3/4$. After finite resultant exclusions no two forbidden polynomial roots coincide. The twelve-test dimension including primality is $59/6$.

At gap 19, each of $(p+19)/20,(19p+1)/20$ has every prime factor in $\{1,7,11\}\bmod19$, or at most six occurrences outside $1\bmod19$. This adds at least $2(15/18)$, with a gain of $1/9$ for each use of the second alternative. [Literal classification](SierpinskiFixed19Structure.md), [reciprocal classification](SierpinskiReciprocal19.md). At 29 each of $(p+29)/30,(29p+1)/30$ has at most six prime factors outside $1\bmod29$, counting multiplicity. This adds $2(27/28)$ and at most twelve marked primes. [Literal classification](SierpinskiPivotSingleTarget.md), [reciprocal classification](SierpinskiExact29.md). Summing the dimensions gives $94/7$. The same large sieve and marking argument proves the displayed estimate. Extra logarithmic losses in the 19 alternatives are absorbed by their dimension gain.

The bound counts the joint misses of these specified tests. A nonempty set of misses is consistent with the [conditional construction of prime inputs with any prescribed least scale](SierpinskiLeastScaleSpectrum.md); a decomposition using a different denominator can still exist.

## Checks

Claude on cc3 independently reviewed the group and sieve arguments and identified the mandatory factor 2. On Acer, direct enumeration checked (1) on all residue multisets of length at most three at $k=19,29,59$ (respectively 1330, 4495 and 35990 inputs), as well as the 15 residues for the mandatory factor 12. cc1 independently checked the twelve-test dimension, the caps of six at 29 and the uniform large-sieve estimate for the two extra gaps. These are written proofs and finite arithmetic checks.
