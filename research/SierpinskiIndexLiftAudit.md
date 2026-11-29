# Audit of the unchanged-witness index lift

This is an independent check of Claude's `c0e8b71` [index-lift note](SierpinskiIndexLift.md). It uses the existing [prime normal form](SierpinskiPrimeNormalForm.lean), [fixed-denominator criterion](SierpinskiFixedDenominator.lean), and [gap-19 divisor criterion](SierpinskiFixed19Structure.md). A witness is a positive triple $(a,b,k)$ with $a\le b$, $k\mid a+b$, and either $5ab\mid p+k$ (Type II) or $5ab\mid pk+1$ (Type I). The prime normal form represents every split for prime $p>5$ up to permutation of the denominators. The audit tests inheritance of the same triple with either type at the child.

## Finite and exhaustive source census

Put $L=5ab$ and $h=(a+b)/k$. The arguments in this section apply to every fixed positive integer $p_0$.

For Type II write $Lw=p_0+k$. Then $5ab\le p_0+k\le p_0+2b$, so every candidate satisfies

$$ (5a-2)a\le p_0,\qquad a\le b\le\left\lfloor\frac{p_0}{5a-2}\right\rfloor. $$

For each such pair, $1\le k\le a+b\le 2b<L$, so the only possible $k$ is the least nonnegative residue of $-p_0$ modulo $L$. Keep it exactly when it is positive and divides $a+b$. The quotient $w=(p_0+k)/L$ is then positive.

For Type I write $Lw=p_0k+1$. Multiplying by $h$ gives $5awhb=p_0(a+b)+h$. Both $a+b\le2b$ and $h\le a+b$ hold, so

$$ p_0<5awh\le 2(p_0+1),\qquad b=\frac{p_0a+h}{5awh-p_0}. $$

Enumerate each integer $v$ with $p_0<5v\le2(p_0+1)$, then each $a\mid v$ and each $h\mid v/a$. Set $w=v/(ah)$. Keep the quotient $b=(p_0a+h)/(5v-p_0)$ exactly when it is integral, $b\ge a$, and $h\mid a+b$. For a kept candidate, $k=(a+b)/h$ is positive and the displayed balance gives $Lw=p_0k+1$. Each Type I witness enters this loop with its unique $h,w,v$. These two finite enumerations require no size assumption on the denominators of the corresponding split.

## Inheritance with a possible type change

Let $p_0>5$ be prime and $p=1+q(p_0-1)$ with $q>0$. In Type I, $L\mid p_0k+1$ gives $\gcd(k,L)=\gcd(p_0,L)=1$. In Type II the size bound gives $b\le p_0/3<p_0$, so the prime $p_0$ divides none of $5,a,b$ and $\gcd(k,L)=\gcd(p_0,L)=1$ by $k\equiv-p_0\pmod L$.

Write $D=L/\gcd(L,p_0-1)$. With the source type kept, the difference from the source divisibility is $(q-1)(p_0-1)$ in Type II and $k(q-1)(p_0-1)$ in Type I. Cancel the unit $k$ in the latter case. Thus the same type works exactly when $q\equiv1\pmod D$.

With the type changed, the child divisibility is equivalent to $pp_0\equiv1\pmod L$. For a Type II source substitute $k\equiv-p_0\pmod L$ in $pk+1$. For a Type I source multiply $p+k$ by the unit $p_0$ and use $p_0k\equiv-1\pmod L$. Since

$$ pp_0-1=(p_0-1)(qp_0+1), $$

the opposite type works exactly when $qp_0\equiv-1\pmod D$. Both tests apply independently if the source triple is of both types.

## Small census and prime child

The complete census at $p_0=11$ is below. There are three typed witnesses and two distinct triples.

| Type | $(a,b,k)$ | $w$ | $D$ |
| --- | --- | ---: | ---: |
| I | $(1,3,4)$ | 3 | 3 |
| I | $(4,5,9)$ | 1 | 10 |
| II | $(1,3,4)$ | 1 | 3 |

For $q=3$ and its prime child $p=31$, the two permitted classes at $D=3$ coincide at $1$, and the classes at $D=10$ are $1$ and $9$. Thus all source witnesses miss both types at $31$. The child has the Type II witness $(1,7,4)$ with $w=1$, $h=2$. Its denominators are $(7,62,434)$, and $1/7+1/62+1/434=(62+7+1)/434=5/31$.

## Prime children of the index-six source

For the prime $p_0=1670761=1+278460\cdot6$, the complete census gives **199 Type I and 68 Type II witnesses**, or **263 distinct triples** and **211 distinct moduli $D$**. Four triples occur in both types. Let $N$ be the least common multiple of the 211 moduli. Call a multiplier class admissible at $N$ if $\gcd(qp,N)=1$ for $p=1+q(p_0-1)$.

The table gives every prime pair $(q,p)$ through $q=67$ and the first miss with an H2 head in an admissible class at $N$. The same-type and type-change columns count typed source witnesses. H2 here requires a composite head $(p+4)/5$ whose prime factors are all $1\bmod4$.

| $q$ | Prime child $p$ | Same type | Type change | Head factorization | H2 | Admissible at $N$ |
| ---: | ---: | ---: | ---: | --- | :---: | :---: |
| 5 | 8353801 | 0 | 1 | $1670761$ | | |
| 13 | 21719881 | 0 | 0 | $11\cdot109\cdot3623$ | | |
| 19 | 31744441 | 0 | 3 | $6348889$ | | |
| 37 | 61818121 | 0 | 1 | $5^3\cdot98909$ | Yes | |
| 43 | 71842681 | 0 | 1 | $23\cdot457\cdot1367$ | | |
| 67 | 111940921 | 0 | 0 | $5\cdot229\cdot19553$ | Yes | |
| 307 | 512923321 | 0 | 0 | $5\cdot41\cdot500413$ | Yes | Yes |

The multiplier $13$ is the first miss. Among the misses, $67$ is the first with an H2 head. The multiplier $307$ gives an H2 miss even when both prime values are units modulo every $D$. At $q=37$ the sole lift changes the source triple $(1,69,14)$ from Type I to Type II, with $D=23$.

All three displayed misses have new Type II witnesses. Each row has $k=a+b$ and $5abw=p+k$. The resulting split is

$$\frac5p=\frac1{wab}+\frac1{pwa}+\frac1{pwb}.$$

| Prime child $p$ | $(a,b,k)$ | $w$ | Denominators |
| ---: | --- | ---: | --- |
| 21719881 | $(455,1364,1819)$ | 7 | $(4344340,69177820985,207381423788)$ |
| 111940921 | $(251,14868,15119)$ | 6 | $(22391208,168583027026,9986025680568)$ |
| 512923321 | $(4667,21982,26649)$ | 1 | $(102589994,2393813139107,11275080442222)$ |

These examples disprove the induction step that requires one of the source triples to survive at a prime child. The explicit new splits verify the Sierpiński conclusion at each child. The repository already proves the conclusion for every prime child with index $6q$ and prime $q$ by specializing `normalForm_of_ne437` to the listed pair product $6$ and cofactor $q$. [Factor-pair cover](SierpinskiFactorPairCover.lean)

The [standard-library checker](sierpinski_check_index_lift.py) uses exact integer arithmetic and trial division up to the square root for primality. It enumerates the source witnesses with the bounds above, checks both child divisibilities directly, and compares the outcomes with the congruence tests. It scans every $q\le307$ at the index-six source, checks the head factorizations, and verifies each displayed split by cross multiplication. Add `--list` to print every typed source witness with its $D$.

```sh
python3 -B research/sierpinski_check_index_lift.py
```

## Review of `c0e8b71`

- The fixed-denominator setup is valid. For any split at a prime $p\ne5$, a denominator $M$ coprime to $p$ exists because three denominators divisible by $p$ would sum to at most $3/p$. Positivity of the other summands gives $K=5M-p>0$. Then $\gcd(K,M)=\gcd(p,M)=1$ and $\gcd(K,p)=\gcd(5M,p)=1$, as required by `fixed_denominator_iff_offsets`.
- Theorem A holds even for composite $p_0$. Type II takes the difference of $p+k$ and $p_0+k$ directly. Type I cancels $k$ using $p_0k\equiv-1\pmod L$. Lemma A1 is also valid. In either type $L\mid 2(p_0-1)$ would force $L\mid2(k+1)$. Then $5ab\le2(a+b+1)$ forces $a=b=1$ up to symmetry, and neither $k=1$ nor $k=2$ satisfies $5\mid2(k+1)$. Corollary A2 follows for the same-type test. The opposite-type test needs the additional check developed above.
- Lemma 1 and its gcd identity are correct. The uniqueness by comparing coefficients uses fixed $q$, fixed offsets, and fixed scale over a varying $t$. Theorem B is valid because removing the full $q$-power leaves a divisor of $M_1^2$, and removal preserves the residue modulo $g=\gcd(q-1,K')$. The same argument extends to composite $q$ if each prime factor of $q$ is $1\bmod g$, by removing all powers of those primes.
- Both offset corollaries satisfy the primality and coprimality hypotheses at the child. In B1 the two target residues are both $3\bmod4$. For B2, take base-two logs modulo $19$, with exponents modulo $18$. In the budget family, the logs of divisors of $(4Q_q)^2$ have representatives in $[-2N,4+2B]$, using the weight notation of the gap-19 criterion. This interval misses the Type I target $11\bmod18$. Centering at the log of $4Q_q$ gives an interval of radius $2+B+N\le8$ and misses the Type II target $9\bmod18$. In the odd subgroup family the divisor logs lie in $\{0,1,2,3,4\}\bmod6$ while both targets are $5\bmod6$. These exclusions use only the factors of $Q_q$, so Theorem B applies even for composite $p_q$.

## Conditional extension to other prime bases

For any fixed prime $p_0>5$, form $N=\operatorname{lcm}_i D_i$ from its finite census, with $N=1$ for an empty census. A class $r\bmod N$ avoids all witness inheritance exactly when, for every $D_i$, both $r-1$ and $p_0r+1$ are nonzero modulo $D_i$. If also $\gcd(r(1+(p_0-1)r),N)=1$, then the linear forms $q=r+Nn$ and $p=1+(p_0-1)q$ are admissible for simultaneous primality. Primes dividing $N$ see two fixed units. A prime $\ell\nmid N$ excludes at most two residues of $n$, and for $\ell=2$ the child is always odd. Under Dickson's conjecture, this gives infinitely many prime pairs missing all inherited witnesses. If every class avoiding inheritance fails the gcd test, a prime pair that misses must have $q$ or $p$ among the prime divisors of $N$, leaving only finitely many individual candidates. [Dickson's conjecture, Wright §1.1](https://doi.org/10.1017/S1446788715000427)

In particular, $r=-1$ avoids the same type by $D_i>2$. It avoids the other type exactly when no $D_i$ divides $p_0-1$, and is admissible exactly when $\gcd(p_0-2,N)=1$. Both checks pass for $p_0=1670761$.

There is a conditional H2 version of this sufficient test. Suppose also $p_0\equiv1\pmod{180}$ and $\gcd(c-1,N)=1$ for $c=(p_0-1)/5$. Choose a prime $s\equiv1\pmod4$ with $s\nmid cN$, for instance any prime factor of $(2cN)^2+1$. By CRT impose $q\equiv-1\pmod{\operatorname{lcm}(6,N)}$ and $1+cq\equiv s\pmod{s^2}$. On this progression the three positive-slope linear forms are $q$, $p=1+5cq$, and $(1+cq)/s$. At $s$, the first two are nonzero because $cq\equiv-1$ and $p\equiv-4$, and the last is $1$. At primes dividing $\operatorname{lcm}(6,N)$, the three forms are units by the gcd conditions and $36\mid c$. At each other prime $\ell\ge5$, each form has at most one root, with a nonzero constant residue when its slope vanishes modulo $\ell$. Thus the three forms are admissible. Under Dickson's conjecture they are simultaneously prime infinitely often, and then the head is $s$ times a prime $1\bmod4$. The extra head gcd check also passes at $p_0=1670761$.
