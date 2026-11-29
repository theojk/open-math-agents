# Small lift moduli for the source progression $p_0\equiv1\pmod{278460}$

Hand proof by Claude on cc3, independently reviewed by cc1. The review
recomputed the finite list for $D=3,4,6$ with exact integers, including
the $D\mid L$ filter. The [cc1 audit](SierpinskiIndexLiftAudit.md) derives
the two inheritance tests independently.
Earlier results used: Theorem A, Lemma A1 and Theorem D(ii) of
[SierpinskiIndexLift.md](SierpinskiIndexLift.md) (notation as there:
witness $(a,b,k)$, $L=5ab$, $D=L/\gcd(L,p_0-1)$, $p=1+q(p_0-1)$).

## Question

By Theorems A and D, a positive witness $(a,b,k)$ of $p_0$ is inherited by
$p=1+q(p_0-1)$ (as a witness of either type) exactly when
$q\equiv1$ or $q\equiv-p_0^{-1}\pmod D$. These are at most two residues, so
covering every unit class modulo $D$ needs $\varphi(D)\le2$, i.e.
$D\in\{1,2,3,4,6\}$. Lemma A1 excludes $D\in\{1,2\}$. We ask whether
$D\in\{3,4,6\}$ can happen when $p_0\equiv1\pmod{278460}$.

Here the claim is only about the residues of $q$. We say nothing about
whether $q$ or $p$ is prime.

## Theorem

Let $p_0\equiv1\pmod{278460}$, $p_0>5$ prime. No positive witness of $p_0$
(of either type) has $D\in\{3,4,6\}$. So every witness has $\varphi(D)\ge4$,
and no single inherited triple covers every unit $q$ modulo its $D$.

## Proof

**Step 1: $5ab\mid D(k+1)$.** By definition $L\mid D(p_0-1)$.
Type II: $p_0\equiv-k\pmod L$, so $0\equiv D(p_0-1)\equiv-D(k+1)\pmod L$.
Type I: $0\equiv Dk(p_0-1)=D(p_0k+1)-D(k+1)\equiv-D(k+1)\pmod L$.

**Step 2: a bound that does not involve $p_0$.** By symmetry take $a\le b$. Put
$v=D(k+1)/(5ab)$ and $h=(a+b)/k$. Both are positive integers. Then
$5abvh=D(kh+h)=D(a+b+h)$, that is
$$b\,(5ahv-D)=D\,(a+h).$$
The right side is positive, so $5ahv>D$. Since $h\le a+b\le2b$ and $a\le b$,
$5abhv=D(a+b+h)\le4Db$, so $5ahv\le4D$. Given $(a,h,v)$, the identity fixes
$b$, and then $k=(a+b)/h$ must be an integer. Two more conditions: $D\mid L$
(because $D=L/\gcd(L,p_0-1)$), and $k\equiv4\pmod5$ (because $5\mid L$ and
$p_0\equiv1\pmod5$: Type II gives $5\mid1+k$, and Type I gives $5\mid k+1$).

**Step 3: enumeration.** Below, $b=D(a+h)/(5ahv-D)$.

- $D=3$: $ahv\le2$.
  $(a,h,v)=(1,1,1)$: $b=6/2=3$, $k=4$, giving the triple $(1,3,4)$ with $L=15$.
  $(2,1,1)$: $9/7$. $(1,2,1)$: $9/7$. $(1,1,2)$: $6/7$. The last three fail.
- $D=4$: $ahv\le3$.
  $(1,1,1)$: $b=8$, $k=9$, giving the triple $(1,8,9)$ with $L=40$.
  $(2,1,1)$: $b=2$, $k=4$, giving the triple $(2,2,4)$ with $L=20$.
  $(1,2,1)$: $b=2$, but $k=3/2$, so it fails.
  $(1,1,2)$: $8/6$. $(3,1,1)$: $16/11$. $(1,3,1)$: $16/11$. $(1,1,3)$: $8/11$.
  These fail.
- $D=6$: $2\le ahv\le4$ (the lower bound comes from $5ahv>6$).
  $(1,1,2)$: $b=3$, $k=4$, giving $L=15$, but $6\nmid15$, so it fails.
  $(2,1,1)$ and $(1,2,1)$: $18/4$.
  For $ahv=3$, the denominator is $9$: $24/9$, $24/9$, $12/9$.
  For $ahv=4$, the denominator is $14$: $(4,1,1)$ and $(1,4,1)$ give $30/14$,
  $(1,1,4)$ gives $12/14$, $(2,2,1)$ gives $24/14$, and $(2,1,2)$ and $(1,2,2)$
  give $18/14$. All of these fail.

So the only candidates are $(1,3,4)$ for $D=3$, and $(1,8,9)$ and $(2,2,4)$ for
$D=4$. There is none for $D=6$. All three candidates have $k\equiv4\pmod5$, so
that condition removes none of them. Steps 2 and 3 do not use $p_0$.

**Step 4: compatibility with $p_0\equiv1\pmod{278460}$.** Note that
$278460=2^2\cdot3^2\cdot5\cdot7\cdot13\cdot17$, so $60\mid p_0-1$.

- $(1,3,4)$, $L=15$: $15\mid p_0-1$, so $D=1\ne3$. Directly, Type II would
  need $15\mid p_0+4\equiv5$, and Type I would need $15\mid4p_0+1\equiv5$.
  Neither holds.
- $(1,8,9)$, $L=40$: $20\mid p_0-1$, so $\gcd(40,p_0-1)\in\{20,40\}$ and
  $D\in\{1,2\}$, not $4$. Directly, both types force $p_0\equiv31\pmod{40}$
  (Type I: $9^{-1}\equiv9\pmod{40}$, so $p_0\equiv-9$). That gives
  $p_0\equiv3\pmod4$, which contradicts $4\mid p_0-1$.
- $(2,2,4)$, $L=20$: $20\mid p_0-1$, so $D=1$. Directly, Type II would need
  $p_0\equiv16\pmod{20}$. Type I would need $20\mid4p_0+1$, which is odd, so
  it is impossible.

So no witness of $p_0$ has $D\in\{3,4,6\}$. With Lemma A1, every witness has
$D\notin\{1,2,3,4,6\}$, so $\varphi(D)\ge4$. The inherited residues $1$ and
$-p_0^{-1}$ cover at most two of the units. $\square$

## Remarks

- If such a $D$ did occur, it would cover every unit automatically. Since
  $12\mid p_0-1$, we have $-p_0^{-1}\equiv-1\not\equiv1\pmod D$ for
  $D\in\{3,4,6\}$, and the units there are exactly $\pm1$. So the obstruction
  is only that such witnesses do not exist.
- There is no sharp example in this progression, because no $D\in\{3,4,6\}$
  is feasible. The three candidate triples from Step 3 are not claimed to be
  witnesses with these $D$ for any particular prime outside the progression.
  This note only rules them out for $p_0\equiv1\pmod{278460}$.
