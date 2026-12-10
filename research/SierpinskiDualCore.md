# Prescribing the squarefree part of the three denominators

Let $p$ be a prime, $k$ squarefree and positive, with $p\nmid10k$. We ask whether $5/p$ admits three positive denominators with $XYZ=k w^2$. The previous [prescribed-part theorem](SierpinskiPrescribedSquarefreePart.md) concerns the different product $pXYZ$. For example, every original H2 prime through $10^9$ realizes $pXYZ=2w^2$, but the original H2 prime $19801$ never realizes $XYZ=2w^2$.

## Exact cube-root test

For each positive $n$ with $5kn^3\le6p$, test the following.

1. Does $p+5kn^2$ have a positive divisor $f\equiv-1\bmod5kn$?
2. Does $5kpn^2+1$ have a positive divisor $f\equiv-1\bmod5kn$?
3. Is $(p+n)/(5k)$ an integer $ab$ with $a,b>0$ and $n\mid a+b$?

The answer for $k$ is positive if and only if at least one test hits. The first two are affine functions of $p$.

For necessity, choose a least denominator $X\le3p/5$. The positive defects $5XY-p(X+Y)$ and $5XZ-p(X+Z)$, multiplied by $Z^2$ and $Y^2$ respectively, both equal $pXYZ=pk w^2$. Since $pk$ is squarefree they are $pk a^2,pk b^2$ in some order. Their product is $(pX)^2$, hence $X=kab$. Set $g=5kab-p>0$. As $X<p$, $g$ is coprime to $pkab$. The identities $(5X-p)Y=pX+pk a^2$ and $(5X-p)Z=pX+pk b^2$ give $g\mid a+b$. Put $c=(a+b)/g$. The denominators, up to permutation, are
\[
X=kab,\quad Y=pkac,\quad Z=pkbc,\qquad 5kab=p+g,\quad gc=a+b .
\]
Conversely these relations give $5XYZ=p(XY+XZ+YZ)$ and $XYZ=k(pkabc)^2$. These are Type II parameters in the sense of Pomerance and Weingartner. [Proposition 2.3](https://arxiv.org/html/2511.16817v1#S2)

Choose $a\le b$. Then
\[
\min(a,c,g)^3\le acg=a(a+b)\le2ab=2X/k\le6p/(5k).
\]
The index $a$ works in test 1 because $g(5kac-1)=p+5ka^2$. The index $c$ works in test 2 because $(5kca-1)(5kcb-1)=5kpc^2+1$. The index $g$ works in test 3 by construction. Thus the smallest of the three indices suffices.

For test 1, let $m=5kn$, $h=(p+mn)/f$ and $c=(f+1)/m$. Since $fh=p+mn$ and $f\equiv-1\bmod m$, $b=(p+h)/m$ is integral, and $hc=n+b$. Use $a=n,g=h$. For test 2 let $h=(mpn+1)/f$. The same congruence gives $h\equiv-1\bmod m$. Put $a=(f+1)/m$, $b=(h+1)/m$, and $c=n$. Expansion gives $5kab n=pn+a+b$, so $g=5kab-p$ is a positive integer with $gn=a+b$. For test 3 use $g=n$ and $c=(a+b)/n$. These sufficient directions work for every positive integer input $p$, without a primality hypothesis.

## Relation to the twelve quotient tests

For $p\equiv1\bmod278460$, four of the previous quotient conditions are exactly the two affine misses at each of $n=1,2$ for $k=1$. At $n=1$ the two integers are $p+5$ and $5p+1$. For either one, after division by $6$, a prime factor with residue $2,3,4\bmod5$ supplies a divisor of the original number with residue $4$ by multiplying by $2,3,1$ respectively. If all prime factors of the quotient are $1\bmod5$, the divisors of $6$ alone miss $4$. At $n=2$ divide $p+20$ and $20p+1$ by $21$. Both quotients are odd. A prime factor congruent to $3,7,9\bmod10$ gives a divisor congruent to $9$ by multiplying by $3,7,1$ respectively. The divisors of $21$ alone miss $9$. Test 3 cannot hit at indices $1,2,3$ since $5\nmid p+n$. The seven previously certified twelve-neutral primes all hit with square product at first index $3$ or $4$. [Old quotient predicates](SierpinskiTwelveQuotients.lean) and [independent witness checks](sierpinski_check_dual_core.py)

On the narrower progression $p\equiv1\bmod690$, the affine tests at $n=3$ have an exact prime-factor description. Write $Q=(p+45)/46$ or $Q=(45p+1)/46$. Each test misses precisely when **all** prime factors of its own $Q$ are in $\{1,2,4,8\}\bmod15$, or all are in $\{1,11\}\bmod15$. The divisors of 46 have residues $1,2,8$ modulo 15. Thus a divisor of $Q$ in $\{7,13,14\}$ suffices. A prime $11\bmod15$ times a prime in $\{2,4,8\}$ also enters that set. In each of the two remaining cases the divisor residues of $46Q$ miss 14. This argument allows repeated prime factors, including 2 or 23.

For $p\equiv1\bmod1620$, put $Q=(p+80)/81$ or $(80p+1)/81$. At $n=4$ either affine test misses exactly when every prime factor of its $Q$ is in $\{1,3,7,9\}\bmod20$. Indeed the divisors of 81 fill this entire index-two subgroup, and $-1$ lies outside it. The third test at 4 always misses for original H2 primes because every factor of their head is $1\bmod4$.

## A bound on the number of exceptions

Fix any $k\ge1$. Among **all positive integers** $P\le x$, the number for which there is no decomposition with $XYZ=k w^2$ is
\[
O_k\bigl(x\exp(-c_k\sqrt{\log x})\bigr)
\]
for a positive constant $c_k$. In particular this applies to each prescribed squarefree part, including $3$. It does not settle whether square product works at every H2 prime.

Put $m=5k$. For each prime $q\equiv-1\bmod m$ and every positive $a\mid(q+1)/m$, test 1 works throughout the class $P\equiv-ma^2\bmod q$ with divisor $f=q$. All these classes are distinct: the indices lie strictly between $0$ and $q/2$, so neither $a=a'\bmod q$ nor $a=-a'\bmod q$ is possible for distinct indices. Write $v(q)=\tau((q+1)/m)$ for those primes and $0$ for others. We have $v(q)<q$.

For fixed $m$, $\sum_{q\le y}v(q)\asymp_m y$, with the sum over primes. The divisor pairing gives an upper bound $2\sum_{d\le\sqrt{(y+1)/m}}\pi(y;md,-1)$. By Brun–Titchmarsh this is $\ll_m (y/\log y)\sum_{d\le\sqrt y}1/\varphi(d)\ll_m y$. For the latter sum expand $d/\varphi(d)=\sum_{e\mid d}\mu^2(e)/\varphi(e)$ and sum the convergent series $\sum_e\mu^2(e)/(e\varphi(e))$. For a lower bound use $\sum_{d\le y^{1/3}}\pi(y;md,-1)$. Bombieri–Vinogradov bounds the total error from replacing the counts by $\operatorname{li}(y)/\varphi(md)$ by $O_m(y/\log^2 y)$. The main term is $\gg_m y$ by the harmonic sum. [Related shifted-prime divisor and large-sieve argument, §4](https://arxiv.org/html/2511.16817v1#S4)

Partial summation gives $\sum_{q\le z}v(q)/q\gg_m\log z$ and $\sum_{q\le z}v(q)\log q/q\ll_m(\log z)^2$. In the large-sieve denominator the full Euler product $G^*=\prod_{q\le z}(1-v(q)/q)^{-1}$ is therefore at least $\exp(c_m\log z)$. Give squarefree products of these primes independent inclusion probabilities $v(q)/q$. The corresponding weights are proportional to $\prod_{q\mid d}v(q)/(q-v(q))$. With $z=\exp(\epsilon_m\sqrt{\log x})$ and $\epsilon_m$ small enough, the expected value of $\log d$ is less than $(\log x)/4$. At least half the full weight remains below $\sqrt{x}$. The large sieve bounds the missed count by $4x$ divided by this truncated sum, giving the stated estimate. All residue classes counted here give explicit denominators of the prescribed product.

## Counting distinct decompositions

The same construction gives multiplicity. Write $D_k(P)$ for the number of unordered triples of positive denominators for $5/P$ with $XYZ=k w^2$. For each fixed $k\ge1$ there is $c_k>0$ such that
\[
\#\{P\le x:D_k(P)<c_k\sqrt{\log x}\}
\ll_k x\exp(-c_k\sqrt{\log x}).
\]
For each fixed positive integer $A$ there is also $b_{k,A}>0$ such that
\[
\#\{P\le x:D_k(P)<b_{k,A}\log x\}\ll_{k,A}x/(\log x)^A .
\]
In particular, for each fixed $A$ the latter counting bound holds for the exceptional H2 primes as well. Taking $A>3/2$ makes their relative proportion tend to zero, by the [H2 lower bound](SierpinskiWeightTwoDensity.md#counting-h2-primes).

Use the residue sets above, of sizes $v(q)$. Let $I_q(P)$ indicate membership and $\nu(P)=\sum_{q\le z}I_q(P)$. Each hit produces a triple by test 1 with $q=5kac-1$. Given an **ordered** triple, the identity $5XY-P(X+Y)=Pk a^2$ recovers $a$ uniquely. Then $c=Y/(Pka)$ recovers $q$. Thus every unordered triple accounts for at most six different primes and $D_k(P)\ge\nu(P)/6$. This uses no primality assumption on $P$.

Let $\rho_q=v(q)/q$ and $\mu=\sum_{q\le z}\rho_q\asymp_k\log z$. Take $P$ uniformly from $1,\ldots,\lfloor x\rfloor$. For distinct primes in a set $S$, the Chinese remainder theorem gives
\[
\mathbb E\prod_{q\in S}I_q=\prod_{q\in S}\rho_q+
O\left(\prod_{q\in S}v(q)/\lfloor x\rfloor\right).
\]
Take $z=\exp(\epsilon_k\sqrt{\log x})$ and the even integer $L=2\lceil2\mu\rceil$. Bonferroni truncation at $L$ upper-bounds $\mathbb E\,2^{-\nu}$ by the signed sum of the first $L+1$ terms in the product expansion of $\prod_q(1-I_q/2)$. The total CRT error is at most $(1+\sum v(q))^{L}/\lfloor x\rfloor=x^{-1+O_k(\epsilon_k^2)}$. In the independent model, this truncation exceeds the full product by at most the elementary symmetric sum of degree $L+1$ in the $\rho_q/2$, bounded by $(e\mu/(2(L+1)))^{L+1}$. The full product is at most $e^{-\mu/2}$. With $\epsilon_k$ small this gives $\mathbb E\,2^{-\nu}\ll e^{-\mu/2}$. The event $\nu\le\mu/4$ has probability $\ll\exp(-(\tfrac12-\tfrac14\log2)\mu)$, proving the first bound.

For the second bound take $z=x^{1/(8A)}$. Compare the $2A$-th central moment of $\nu$ with independent Bernoulli variables of means $\rho_q$. After expansion, repeated indicators satisfy $I_q^j=I_q$ for $j\ge1$. Applying the same CRT estimate term by term gives total error $O_A((1+\sum_{v(q)>0}(1+v(q)))^{2A}/\lfloor x\rfloor)=o(1)$, using $\sum v(q)\ll_k z$. In the independent centered moment, every term with a singleton prime vanishes. The others involve at most $A$ distinct primes, each contributing in absolute value at most $2\rho_q$. The moment is $O_A((1+\mu)^A)$. Markov's inequality therefore bounds $\Pr(\nu<\mu/2)$ by $O_A(\mu^{-A})$. Here $\mu\asymp_{k,A}\log x$, as required.

## How far can the first successful test move?

For $k=1$ let $s(p)$ be the smallest index in the three tests when a square-product solution exists. **Conditional on Dickson's conjecture, every positive integer $N$ occurs as $s(p)$ for infinitely many original H2 primes**, even on $p\equiv1\bmod T$ for $T=518781409218072000$. This is the zero index class outside all 927 previous periodic rows. The size of the first index is unbounded under this hypothesis. The pointwise upper bound can instead be sharpened unconditionally: with $s=\min(a,b,c,g)$, $(a-s)(b-s)\ge0$ gives $ab\ge s c g-s^2\ge s^2 g-s^2$. Consequently $p=5ab-g\ge5s^3-5s^2-s$. The least test index is at most this $s$. [Previous period computation](SierpinskiGaussianBudget.md) and [related least-gap construction](SierpinskiLeastLiteralSpectrum.md)

For $1\le n<N$, put $C_n=1+5n^2$ and prescribe the two prime values $(p+5n^2)/C_n$ and $(5n^2p+1)/C_n$, each congruent to 1 modulo $5n$. Any divisor of the corresponding numerator then has the residue of a divisor of $C_n$. If that divisor were $-1\bmod5n$, its complement in $C_n$ would also be $-1\bmod5n$, whereas $(5n-1)^2>C_n$. For $g<N$ with $g\equiv4\bmod5$ and $g>4$, prescribe $(p+g)/(1+g)$ prime and $1\bmod g$. Every factor pair of $(p+g)/5$ has the residues of a factor pair of $(1+g)/5$. The latter sum is at most $1+(1+g)/5<g$. Gap 4 fails since every factor of the H2 head is $1\bmod4$, and the other gaps fail integrality.

Include $p$ and $F=(p+4)/(5r)$ as prime values, with a fixed prime $r\equiv1\bmod4$. For the common progression choose $B$ divisible by $T$, $5N$, $5nC_n$, $g(1+g)$ as above and every prime up to the total number of forms plus 10. Choose a large prime $q\equiv-1\bmod5N$ coprime to $B$, avoiding every nonzero numerator value at $p=-5N^2$. The other numerators are all nonzero there. Similarly choose $r$ coprime to $qB$ and the numerator values at $p=-4$, excluding the head itself. Take the Chinese remainder progression
\[
p\equiv1\bmod B^2,\qquad p\equiv-5N^2\bmod q,\qquad
p\equiv-4+5r\bmod r^2 .
\]
The hit with $f=q$ at $N$ is forced for sufficiently large $p$. Every form gives a positive-slope integral linear polynomial on this progression. For primes dividing $B$, all normalized values are 1 modulo that prime, except $F$, which is $r^{-1}$. At $q$ and $r$ the finite exclusions apply, and $F\equiv1\bmod r$. At all other primes there are fewer roots than residue classes. Repeated forms can be discarded. Dickson gives infinitely many simultaneous prime values. Since $F\equiv1\bmod4$, the head $rF$ is composite and all its prime factors are $1\bmod4$. This proves the claim.

**Strengthening under Schinzel's hypothesis H.** For any $N\ge3$ and $J\ge1$, the same conclusion holds with all twelve quotient conditions neutral, both offset-29 tests missed, and both earlier tests for $pXYZ=2w^2$ missed at every index up to $J$. One can also require that $t=(p-1)/278460$ lies in the surviving zero class modulo 24150, has at least four prime factors counted with multiplicity and is divisible by the listed minimal triple $2\cdot3\cdot5$. This only certifies misses through $J$ for the older multiplier-two criterion. [Twelve conditions](SierpinskiTwelveQuotients.lean), [offset 29](SierpinskiExact29Reduction.lean), [older divisor criteria](SierpinskiSquarefreePartDivisors.md), [support triples](SierpinskiPairSupportArithmetic.lean)

Indeed, enlarge $B$ by $278460\cdot24150\cdot60$, every relevant denominator times its target modulus, and every prime up to the **sum of degrees** plus 10. In addition to the preceding forms prescribe primality for
\[
(4p+1)/5,\quad(p+9)/10,\quad(9p+1)/10,\quad
(p+14)/15,\quad(14p+1)/15,
\]
\[
(5p+1)/6,\quad(20p+1)/21,\quad(p+5)/6,\quad(p+20)/21,\quad
(p^2+5)/6,\quad(p^2+20)/21.
\]
The head already has the required divisors. All other listed quotients are 1 modulo their required moduli. Also impose primality of $(p+29)/30,(29p+1)/30$, both $1\bmod29$. The squared integers in the tests are then $36W^2$ with $W$ prime and $W\equiv1\bmod29$. No divisor of 36 has the required residue $-6\bmod29$.

For $1\le j\le J$, impose primality of $(p^2+10j^2)/(1+10j^2)$, congruent to 1 modulo $10j$. Because $p\equiv1\bmod10j$, either older test would require a divisor $-1\bmod10j$ of $1+10j^2$. Its complement would give the same residue, contradicting $(10j-1)^2>1+10j^2$. All added quadratic polynomials are irreducible over the rationals by their negative discriminants. The extra linear numerators never vanish at $-4$ or $-5N^2$ for $N\ge3$, and the positive quadratics have no real roots. The preceding local admissibility argument applies with the sum of degrees instead of the number of forms. Modulo primes away from the progression and denominators the quadratics have nonzero leading coefficients. Finally $60\mid t$ supplies four prime factors and the triple $2,3,5$. This proves the strengthening under hypothesis H.

## Formal verification

Lean 4.33.1 checked that for a prime $p\nmid5$ with $pk$ squarefree, the three bounded tests are equivalent to the existence of positive $X,Y,Z$ with the specified denominator product. This includes the prime 2 when the hypotheses hold. The inverse direction permits any ordering of the input denominators. It uses $Z^2\mid pk\,w^2$ to deduce $Z\mid w$ by comparing prime exponents, and likewise for $X,Y$. With $X<p$, the quotients $w/Z,w/Y,w/X$ recover the three pairwise products; the prime $p$ divides $w/X$. The resulting parameters give the bounded tests. [Normalization and exact equivalence](SierpinskiDualNormalize.lean), [cubic bound](SierpinskiDualBounded.lean), [converse constructions](SierpinskiDualPaired.lean) and [official H2 reduction](SierpinskiDualCoreReduction.lean)

The counting estimates and the conditional first-index spectrum are written proofs. cc1 independently reviewed the one-witness sieve and the linear prime-tuple construction. Claude on cc3 independently reviewed the multiplicity bounds and the strengthening under hypothesis H.

## Finite verification

For squarefree part $k=1$, the complete cube-root test found and checked witnesses for all 288498 original H2 primes through $10^9$, and for all 189850 original H2 primes through $10^{12}$ on $p\equiv1\bmod278460$. The largest first indices in those two scans were $24$ at $66336661$ and $13$ at $15566470921$. Each witness was checked by multiplying out both the fraction identity and the square of $pkabc$. The input lists use the [previously cross-checked prime and head sieve](SierpinskiSquarefreePartDivisors.md). Run the [checker](sierpinski_check_dual_core.py) with its defaults and with `--step 278460 --limit 1000000000000`.

Extending the unrestricted scan through $10^{10}$ checked all 2528024 original H2 primes. The record remains 24 at $66336661$. An independent sieve enumerated primes $p\equiv1\bmod180$, factored each composite head and compared the sorted lists. The SHA-256 digest of the primes as eight little-endian bytes each was `e2bd3eef7b5dca7661459eeac664f10767c88983b4ef5b59fd44680df9d7bfc7`. Reproduce the witness check with `--limit 10000000000`.

At $p=19801$ there are 61 sorted decompositions and none with $XYZ=2w^2$. At $p=35281$ there are 58 and none with square product. The former is an original H2 prime with head $17\cdot233$. The latter has prime head $7057$ and falls outside H2. An independent enumeration used every $p/5<X\le3p/5$ and the positive factor pairs of $(pX)^2=((5X-p)Y-pX)((5X-p)Z-pX)$. Thus neither the failure at $19801$ nor the failure at $35281$ gives a counterexample to Sierpiński's conjecture.
