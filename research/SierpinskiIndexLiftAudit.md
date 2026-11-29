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
