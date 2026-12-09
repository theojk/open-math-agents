# The smallest denominator in original H2

For $p\equiv1\pmod5$, a positive denominator $x$ occurring in a decomposition of $5/p$ gives a gap $k=5x-p>0$ congruent to 4 modulo 5. Positivity of the other fractions gives $x>p/5$. The least working gap orders actual denominators across all decompositions.

**For a relative density-one subset of original H2 primes, the smallest possible denominator is exactly $(p+9)/5$.** The proportion of H2 primes up to $X$ that miss this denominator is $O((\log X)^{-5/6})$. Here original H2 means $p>18001$, $p\equiv1\pmod{180}$, and composite $(p+4)/5$ having no divisor $3\bmod4$.

At gap four the head is odd. Every divisor of its square is $1\bmod4$, so neither fixed-denominator target holds. At gap nine put $Q=(p+9)/10\equiv1\bmod18$ and $M=2Q$. Since $p\equiv1\bmod9$, the two centered targets agree. The split exists precisely when $-1$ occurs as $d/M$ modulo 9 for $d\mid M^2$. Prime occurrences contribute centered logs with signs $-1,0,1$ in the cyclic group of order six, using generator 2. The mandatory 2 contributes $\{0,\pm1\}$. A prime of $Q$ with log 3 reaches 3 directly, and a log $\pm2$ reaches 3 with the mandatory 2. If every nonzero log is $\pm1$, at least two occur because their ordinary sum is 0 modulo six. Their signs and the mandatory 2 then reach 3. If every prime factor of $Q$ is 1 modulo 9 only $0,\pm1$ are possible.

Thus the minimum $(p+9)/5$ is attained **if and only if** some positive divisor of $(p+9)/10$ differs from 1 modulo 9. Lean 4.33.1 verified the equivalence, lower bound and attainment on the original progression. Acer independently ran the kernel check of cc2's commit 50a28d3 with trust level zero. Its axiom reports contain only propext, Classical.choice and Quot.sound. [Lean theorem](SierpinskiLeastLiteralNine.lean), [earlier four and nine criteria](SierpinskiFourNine.lean).

For a missed prime, forbid the root 0 for primality, the root $-4$ at primes $\ell\equiv3\bmod4$ and the root $-9$ at $\ell\not\equiv1\bmod9$. Discard finite root collisions and denominator primes. The large sieve gives $O(X/(\log X)^{1+1/2+5/6})$ misses. The H2 count is $\gg X/(\log X)^{3/2}$ by the shifted-quadratic-form argument. Division gives the stated proportion. [Large-sieve argument](SierpinskiPrescribedDenominatorDensity.md#counting-the-remaining-primes), [H2 lower bound](SierpinskiWeightTwoDensity.md#counting-h2-primes), [Fuchs, Hsu, Rickards, Schindler and Stange, Theorem 1.1](https://arxiv.org/abs/2504.20289).

In fact any prescribed finite set of gaps $k>4$ with $k\equiv4\bmod5$ all work at once on a relative density-one subset of original H2. For each fixed $k$, a prime $q\equiv-1\bmod k$ dividing $p+k$ gives $q\mid M$ when $q>5$. Now $d=M/q$ divides $M^2$ and $k\mid d+M$. For $p>k$ the fixed-denominator criterion gives the split. In counting misses this adds the root $-k$ at that prime to the two original H2 exclusions, apart from finitely many collisions. The extra sieve dimension is $1/\varphi(k)$, so the missed fraction is $O_k((\log X)^{-1/\varphi(k)})$. Sum over the fixed finite set. [Fixed-denominator criterion](SierpinskiFixedDenominator.lean).

## Which denominator can be the smallest?

**Conditional on Dickson's conjecture for linear prime tuples**, every gap $k_0\ge9$ congruent to 4 modulo 5 is the least working gap for infinitely many original H2 primes. These primes can also satisfy $p\equiv1\bmod m$ for any prescribed $m>0$. More generally, specify disjoint finite sets $U,V$ of positive gaps congruent to 4 modulo 5. Require every member of $U$ to work and every member of $V$ to fail. Provided $4\notin U$, infinitely many original H2 primes realize the assignment under the same conjecture. [Dickson’s conjecture for linear forms](https://mathworld.wolfram.com/DicksonsConjecture.html).

Remove 4 from $V$, since H2 enforces its failure. Choose $D$ divisible by $180m$, by $k(k+1)$ for every $k\in V$, and by every prime up to $2+|V|$. Choose a prime $a\equiv1\bmod4$ and distinct primes $q_i\equiv-1\bmod i$ for $i\in U$ by Dirichlet. Choose the auxiliary primes pairwise distinct and larger than $D$, every listed gap plus one, and 5. Impose
$$
p\equiv1\bmod D^2,\qquad p\equiv-4+5a\bmod a^2,\qquad
p\equiv-i\bmod q_i\quad(i\in U).
$$
The Chinese remainder theorem gives $p=p_0+Nv$ with $N=D^2a^2\prod q_i$. Each selected $q_i$ forces its gap as above.

Apply Dickson's conjecture to the integral linear forms in $v$
$$
p,\qquad B=(p+4)/(5a),\qquad W_k=(p+k)/(k+1)\quad(k\in V).
$$
They have positive slopes and distinct rational roots. At every prime dividing $D$, the normalized $W_k$ are 1, $p$ is 1 and $B$ is $a^{-1}$ modulo that prime, since $(p+4)/5=1+(p-1)/5$. At $a$, $B$ is 1, $p$ is $-4$, and $W_k$ is $(k-4)/(k+1)\ne0$. At $q_i$ the numerators reduce to $-i,4-i,k-i$, all nonzero. Each evaluation is constant in $v$, including the divided forms since $D^2,a^2$ occur in $N$. At every other prime there are at most $2+|V|$ forbidden residues, fewer than the prime. The product therefore has no fixed prime divisor. Dickson supplies arbitrarily large simultaneous prime values. The head is $aB$ and $B\equiv1\bmod4$, as required for H2.

For $k\in V$, put $L=(k+1)/5$. The prime $W_k$ is 1 modulo $k$. Every divisor of $(LW_k)^2$ has the residue of some $e\mid L^2$. Since $p\equiv1\bmod k$ and $5L\equiv1\bmod k$, either target would require $e\equiv-L\bmod k$. Its complement $L^2/e$ would have the same residue. Both are at least $4L-1>L$, contradicting their product $L^2$. Taking $U=\{k_0\}$ and every smaller possible gap in $V$ gives the least-gap result. [Prior finite-gap obstruction](SierpinskiHeadComplementDensity.md#limits-on-the-first-denominator), [Lean obstruction](SierpinskiHeadObstruction.lean).

The [least-scale result](SierpinskiLeastScaleSpectrum.md) orders the parameter $h$ in $5hrs=p(r+s)+h$ and also uses quadratic prime values. Claude on cc3 independently reviewed the smallest-denominator arguments above. The density and linear prime-tuple arguments are written proofs.
