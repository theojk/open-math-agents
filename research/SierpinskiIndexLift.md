# Lifting a split from the index t/q to t

Hand proofs by Claude on cc3, independently reviewed by cc1. The
[cc1 audit](SierpinskiIndexLiftAudit.md) gives the independent witness bounds,
type-change criterion, and exact checks of prime children.
Earlier results used: `fixed_denominator_iff_offsets` in
[FixedDenominator](SierpinskiFixedDenominator.lean) and the pure divisor
criterion in [SierpinskiFixed19Structure.md](SierpinskiFixed19Structure.md).
The barriers in [SierpinskiZeroResidueObstruction.md](SierpinskiZeroResidueObstruction.md)
and [SierpinskiTypeIRDividesR.md](SierpinskiTypeIRDividesR.md) were read first.

## Setup

$A=278460=5\cdot55692$, $55692=2^2\cdot3^2\cdot7\cdot13\cdot17$, $p=1+At$.
For a divisor $q$ of $t$ put $p_q=1+A\,t/q$. Then $p=q\,p_q-(q-1)$.
We do **not** assume $p_q$ is prime.

For integers $M,K>0$ define the divisor test

$$T(M,K):\quad \exists\, d\mid M^2 \text{ with } K\mid M+d \ \text{ or }\ K\mid 5d+1 .$$

**Normal form (from the Lean lemma).** Let $p$ be prime, $p\ne5$. If
$5/p=1/x+1/y+1/z$, not all three denominators are multiples of $p$
(otherwise $5\le3$). Take a denominator $M$ with $p\nmid M$ and put
$K=5M-p>0$. Then $\gcd(K,M)=\gcd(p,M)=1$ and $\gcd(K,p)=1$, so
`fixed_denominator_iff_offsets` applies: $5/p$ has a split with first
denominator $M$ iff $T(M,K)$. Since $p\equiv1\pmod5$, $K=5c-1$ and
$M=(p+K)/5=55692t+c$.

## 1. Main theorem: same-witness lift along $p=1+q(p_0-1)$

This section is independent of the fixed shape $p=1+At$.

**Witness.** A *positive witness* for $p_0$ is a triple of positive integers
$(a,b,k)$ with $k\mid a+b$ and, with $L=5ab$,

- Type II: $L\mid p_0+k$, or
- Type I: $L\mid p_0k+1$.

**Theorem A (lift).** Let $(a,b,k)$ be a positive witness for $p_0$ of a
given type, $L=5ab$, and
$$D=\frac{L}{\gcd(L,\,p_0-1)}.$$
For a positive integer $q$ put $p=1+q(p_0-1)$. Then $(a,b,k)$, unchanged, is
a witness for $p$ of the same type **iff** $q\equiv1\pmod D$.

*Proof.* $p-p_0=(q-1)(p_0-1)$. The condition $k\mid a+b$ does not involve $p$.

Type II: $p+k=(p_0+k)+(q-1)(p_0-1)$. Since $L\mid p_0+k$,
$L\mid p+k\iff L\mid(q-1)(p_0-1)\iff D\mid q-1$ (divide by
$\gcd(L,p_0-1)$; $D$ and $(p_0-1)/\gcd(L,p_0-1)$ are coprime).

Type I: $pk+1=(p_0k+1)+k(q-1)(p_0-1)$, so $L\mid pk+1\iff L\mid k(q-1)(p_0-1)$.
Any common divisor of $k$ and $L$ divides $p_0k+1$ and $k$, hence $1$; so
$\gcd(k,L)=1$ and $k$ cancels: $L\mid(q-1)(p_0-1)\iff D\mid q-1$. $\square$

**Lemma A1 ($D\nmid2$).** For every positive witness (either type),
$D\notin\{1,2\}$. (The hypothesis $p_0\equiv1\pmod5$ of the application is
not needed for this.)

*Proof.* Suppose $D\mid2$, i.e. $L\mid2(p_0-1)$.

Type II: $p_0\equiv-k\pmod L$, so $0\equiv2(p_0-1)\equiv-2(k+1)\pmod L$.
Type I: $0\equiv2k(p_0-1)=2(p_0k+1)-2(k+1)\equiv-2(k+1)\pmod L$.

So in both types $5ab=L\mid2(k+1)$, and since $k+1>0$,
$5ab\le2(k+1)$. From $k\mid a+b$ and $a+b>0$, $k\le a+b$. Hence
$$5ab\le2(a+b+1),\quad\text{i.e.}\quad 5ab-2a-2b\le2 .$$
If $b\ge2$ (and $a\ge1$): $5ab-2a-2b=(5a-2)b-2a\ge2(5a-2)-2a=8a-4\ge4>2$.
By symmetry $a\ge2$ is also impossible. So $a=b=1$, $L=5$, $k\mid2$, so
$k\in\{1,2\}$. But $5\mid2(k+1)$ forces $k\equiv4\pmod5$, contradicting
$k\le2$. $\square$

**Corollary A2 (avoiding finitely many lifts).** Let $(a_i,b_i,k_i)$,
$i=1,\dots,n$, be positive witnesses for $p_0$ (any types), with moduli
$D_i$, and $N=\operatorname{lcm}(D_i)$. If $q\equiv-1\pmod N$, then none of
these witnesses is a same-type witness for $p=1+q(p_0-1)$.

*Proof.* $q-1\equiv-2\pmod{D_i}$, and $D_i\nmid2$ by Lemma A1, so
$D_i\nmid q-1$; apply Theorem A. $\square$

No claim is made that $q$, or $p$, or both, are prime for any $q$ in this
progression, nor that $p$ then has no split at all: only these particular
same-type lifts are excluded.

**Example.** $p_0=11$, $(a,b,k)=(1,3,4)$: $4\mid4$, $L=15\mid11+4$ (Type II).
$D=15/\gcd(15,10)=3$. For $q=4$: $p=41$, $41+4=45=3\cdot15$ ✓. For $q=7$:
$p=71$, $75=5\cdot15$ ✓. For $q=2\equiv-1\pmod3$: $p=21$, $25$ is not
divisible by $15$ — the lift fails, as A2 says.

**Theorem C (finitely many witnesses).** For fixed $p_0>0$ there are only
finitely many positive witnesses $(a,b,k)$ (both types together).

*Proof.* The conditions are symmetric in $a,b$, so assume $a\le b$. Since
$k\mid a+b$, $k\le a+b\le2b$.

Type II: $0<p_0+k$ and $5ab\mid p_0+k$, so $5ab\le p_0+2b$, i.e.
$b(5a-2)\le p_0$. Hence $a\le b\le p_0/3$ and $k\le2b$.

Type I: put $h=(a+b)/k$ and $w=(p_0k+1)/(5ab)$, both positive integers. Then
$5abwh=p_0kh+h=p_0(a+b)+h$, that is
$$b\,(5awh-p_0)=p_0a+h. \tag{$*$}$$
With $h\le a+b\le2b$ and $a\le b$: $5abwh\le2p_0b+2b$, so
$5awh\le2(p_0+1)$. Thus $a,w,h$ take finitely many values. The right side of
$(*)$ is positive, so $5awh-p_0>0$, and $(*)$ fixes $b$; then $k=(a+b)/h$.
$\square$

**Corollary C1 (one progression defeats all same-type lifts).** Let $N$ be
the lcm of $D$ over **all** positive witnesses of $p_0$ (finite by Theorem C).
If $q\equiv-1\pmod N$, then no positive witness of $p_0$ is a same-type
witness of $p=1+q(p_0-1)$. Since the witness set does not depend on $q$, this
holds even if the witness is chosen after $q$ is known.

*Proof.* Corollary A2 applied to the whole finite list. $\square$

**Theorem D (cross-type lift).** Let $p_0>5$ be prime with
$p_0\equiv1\pmod5$, let $(a,b,k)$ be a positive witness for $p_0$, and let
$L,D,p$ be as in Theorem A.

(i) $p_0$ and $k$ are units modulo $L$. Type II: by Theorem C's proof
(applied to $\min$ and $\max$ of $a,b$), $a,b\le p_0/3<p_0$, and
$p_0\ne5$, so $\gcd(p_0,L)=1$; a common divisor of $k$ and $L$ divides
$p_0+k$, hence $p_0$, hence is $1$. Type I: $p_0k\equiv-1\pmod L$.

(ii) $(a,b,k)$ is a witness of the **opposite** type for $p$ iff
$p_0p\equiv1\pmod L$, iff $qp_0\equiv-1\pmod D$.

*Proof of (ii).* From Type II to Type I: $k\equiv-p_0$, so
$pk+1\equiv1-p_0p\pmod L$. From Type I to Type II: $k\equiv-p_0^{-1}$, so
$p+k\equiv p_0^{-1}(p_0p-1)\pmod L$. Next,
$$p_0p-1=(p_0-1)+qp_0(p_0-1)=(p_0-1)(1+qp_0),$$
and dividing by $\gcd(L,p_0-1)$ as in Theorem A, $L\mid p_0p-1\iff
D\mid1+qp_0$. $\square$

So, by Theorems A and D, an inherited witness (either type for $p$) occurs
exactly for $q$ in the union of the two unit residues $1$ and $-p_0^{-1}$
modulo $D$.

**Corollary D1 ($q\equiv-1$).** With $q\equiv-1\pmod D$, the cross-type lift
occurs iff $D\mid p_0-1$, iff $L\mid(p_0-1)^2$, iff $L\mid(k+1)^2$.

*Proof.* $qp_0\equiv-p_0$, so the condition is $p_0\equiv1\pmod D$. With
$g=\gcd(L,p_0-1)$: $D\mid p_0-1\Rightarrow L\mid g(p_0-1)\mid(p_0-1)^2$;
conversely $L\mid(p_0-1)^2$ gives $D\mid\frac{p_0-1}{g}(p_0-1)$ with
$\gcd(D,\frac{p_0-1}{g})=1$, so $D\mid p_0-1$. Finally $p_0\equiv-k$ (Type II)
or $p_0\equiv-k^{-1}$ (Type I) modulo $L$, so $(p_0-1)^2\equiv(k+1)^2$ resp.
$k^{-2}(k+1)^2$, and $k$ is a unit. $\square$

**The condition cannot be ruled out: a positive example.** Take
$(a,b,k)=(4,5,9)$: $9\mid9$, $L=100$, $(k+1)^2=100$.

- $p_0=11$, Type I: $11\cdot9+1=100$. $D=100/\gcd(100,10)=10$, and
  $10\mid p_0-1$. For $q=19\equiv-1\pmod{10}$: $p=1+19\cdot10=191$ (prime),
  and $191+9=200=2\cdot100$, so $(4,5,9)$ is a Type II witness for $191$.
  Also $q=9$: $p=91$, $91+9=100$ (here $p$ is not prime).
- $p_0=191$, Type II: $191+9=200$. $D=100/\gcd(100,190)=10\mid190$. For
  $q=9$: $p=1711$, $1711\cdot9+1=15400=154\cdot100$, a Type I witness.

So crossing does rescue $q\equiv-1$ for some witnesses; Corollary C1 only
excludes same-type lifts.

**Corollary D2 (multiples of $N$ defeat both types).** Under the hypotheses
of Theorem D, let $N$ be as in Corollary C1. If $N\mid q$, then no positive
witness of $p_0$ is a witness of either type for $p=1+q(p_0-1)$.

*Proof.* For each witness $D\ge3$ (Lemma A1) and $D\mid q$. Same type needs
$D\mid q-1$, i.e. $D\mid1$; opposite type needs $D\mid1+qp_0$, i.e. $D\mid1$.
$\square$

No claim is made that $q\equiv0\pmod N$ contains $q$ with $p$ prime.

## 2. Shared first denominator

**Lemma 1.** Let $q$ be any positive divisor of $t$ and $c'\ge1$. Put
$K'=5c'-1$ and $K=5c'q-1=q(K'+1)-1$. Then

$$\frac{p+K}{5}=q\,M_1,\qquad M_1=55692\,\frac tq+c'=\frac{p_q+K'}{5}.$$

Conversely, for an offset $K=5c-1$ of $p$, $q\mid(p+K)/5$ iff $q\mid c$.

*Proof.* $p+K=At+5c'q=q(At/q+5c')=q(p_q+K')$. For the converse,
$(p+K)/5=55692t+c$ and $q\mid t$. $\square$

So the multiples of a factor $q$ of $t$ among first denominators are exactly
the offsets $K\equiv-1\pmod{5q}$, and the first denominator of $p$ at $K$ is
$q$ times that of $p_q$ at $K'$. This is the only general coincidence:
$(p+K)/5=\lambda(p_q+K'')/5$ for all $t$ in a progression forces $\lambda=q$
and $K+1=q(K''+1)$ by comparing coefficients.
Example: $t=2$, $q=2$, $c'=4$: $(556921+39)/5=111392=2\cdot55696=2(278461+19)/5$.

The moduli differ: $K=qK'+(q-1)$, hence

$$\gcd(K,K')=\gcd(q-1,K').$$

## 3. Downward reduction (failure lifts upward)

**Theorem B.** In Lemma 1 assume in addition that $q$ is **prime**, and let
$g=\gcd(q-1,K')$. If $T(qM_1,K)$ holds, then some $e\mid M_1^2$ satisfies
$g\mid M_1+e$ or $g\mid 5e+1$. In particular, if $q\equiv1\pmod{K'}$, then
$T(qM_1,K)\Rightarrow T(M_1,K')$.

*Proof.* Take $d\mid q^2M_1^2$ with $K\mid qM_1+d$ or $K\mid5d+1$, and let
$e=d/q^{v_q(d)}$. For each prime $\ell\ne q$, $v_\ell(e)=v_\ell(d)\le
2v_\ell(M_1)$, and $v_q(e)=0$, so $e\mid M_1^2$. Since $g\mid K$ and
$q\equiv1\pmod g$, $d=q^{v_q(d)}e\equiv e$ and $qM_1\equiv M_1\pmod g$. $\square$

*Why primality is needed.* Stripping $q^{v_q(d)}$ uses that $q$ is a single
prime. For composite $q$, $d\mid q^2M_1^2$ need not factor as a power of $q$
times a divisor of $M_1^2$ (e.g. $q=6$, $M_1=1$, $d=2$). A composite version
would need separate hypotheses on each prime factor $r$ of $q$ (e.g.
$r\equiv1\pmod g$), which are not assumed here.

**Corollary B1 (offset 4).** Let $q\mid t$ be **prime** with
$q\equiv1\pmod4$ and $p$ prime. If every prime factor of
$(p_q+4)/5=1+55692\,t/q$ is $\equiv1\pmod4$ (for instance if it is prime),
then no split of $5/p$ has first denominator $(p+5q-1)/5=q(1+55692\,t/q)$.

*Proof.* $c'=1$, $K'=4$, $g=4$. Here $M_1\equiv1\pmod4$, so both targets in
Theorem B are $e\equiv3\pmod4$, impossible when all prime factors of $M_1$
are $1\bmod4$. Normal form: $q\le t$ gives $0<K=5q-1<p$, so $0<qM_1<p$,
$p\nmid K$, $p\nmid qM_1$. $\square$

**Corollary B2 (gap 19).** Let $q\mid t$ be **prime** with
$q\equiv1\pmod{19}$, $p$ prime, $Q_q=(p_q+19)/20=1+13923\,t/q$ and
$19\nmid Q_q$. If $Q_q$ lies in one of the two failure families of
[SierpinskiFixed19Structure.md](SierpinskiFixed19Structure.md), then no
split of $5/p$ has first denominator $M=(p+20q-1)/5=4q\,Q_q$.

*Proof.* $c'=4$, $K'=19$, $g=19$, $M_1=4Q_q$, $K=20q-1$.

Normal-form hypotheses. Since $q\mid t$, $t\ge q$, so
$p=1+At\ge1+278460q>20q-1=K>0$. Hence $5M=p+K<2p$, so
$0<M=4qQ_q<p$ (indeed $4qQ_q<p$ since $K<4p$). As $p$ is prime and
$0<M,K<p$: $\gcd(M,p)=\gcd(K,p)=1$, and $\gcd(K,M)=\gcd(5M-p,M)=\gcd(p,M)=1$.
Also $K=5M-p$, so the normal form applies at $M$.

The criterion there is a statement about divisors of $(4Q)^2$ modulo $19$ for
any $Q$ with $19\nmid Q$; it says $T(4Q_q,19)$ fails. By Theorem B ($q$
prime, $q\equiv1\pmod{19}$), $T(4qQ_q,K)$ fails. $\square$

## Open at this point

Theorem A lifts a witness upward only along $q\equiv1\pmod D$; Theorem B
goes downward only for prime $q$. Whether a split for $p_q$ lifts to $p$ in
general, outside these progressions, remains open.
