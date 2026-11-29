# Reciprocal Type I at offset 19

Let $p=1+278460t$, $Q=(p+19)/20=1+13923t$ and
$V=(19p+1)/20=19Q-18=1+264537t$. In particular $V\equiv1\pmod{19}$.
Set $x=4V$. The Type I normal-form condition at offset 19 is
$ab\mid x$ and $19\mid a+b$ for positive $a,b$. It is equivalent to
the existence of $d\mid x^2$ with $d/x\equiv-1\pmod{19}$, where the
ratio is reduced and its denominator is inverted modulo 19. Indeed,
$a'=a/\gcd(a,b)$ and $b'=b/\gcd(a,b)$ still satisfy $19\mid a'+b'$
since $19\nmid x$. Take $d=(x/b')a'\mid x^2$. Conversely, with
$g=\gcd(d,x)$, write $d/x=(d/g)/(x/g)=a'/b'$. The denominator divides
$x$. From $d\mid x^2$ we get $a'\mid b'x$, hence $a'\mid x$ by
coprimality. Thus $a'b'\mid x$ and the congruence gives $19\mid a'+b'$.
The target is $d\equiv-4\pmod{19}$. The complementary-divisor Type I
test at the first denominator $(p+19)/5$ instead uses divisors of $(4Q)^2$
and target $15$.

## Exact failure on V

For each prime factor of $V$, counted with multiplicity, use its signed
base-two logarithm $j\in[-8,9]$ modulo 19. Let $B$ sum the positive
logs and $N$ sum the absolute values of the negative logs. The reciprocal
test fails exactly when either $V$ is odd and all its prime factors are
in $\{1,7,11\}\pmod{19}$, or $B=N\le3$. The two cases overlap only
when all prime factors have residue 1.

The [fixed-19 interval argument](SierpinskiFixed19Structure.md) applies to
centered logs of $d/x$, with $a_2=2+v_2(V)$ copies of $\{-1,0,1\}$
and a contribution $\{-s,0,s\}$ for each odd-prime occurrence of
magnitude $s=|j|$. These sums give every divisor ratio, since at each
prime the centered exponents range from minus its exponent in $x$ to
plus that exponent. The test asks for log $9$ modulo $18$.

If $a_2\ge9$, the initial interval $[-a_2,a_2]$ reaches $9$. Otherwise,
any $s\ge9-a_2$ reaches $9$ with the initial interval, since $s\le9$.
Thus failure forces $s\le8-a_2$. If $a_2=2$ and a magnitude $6$ occurs,
any second magnitude $1\le s\le5$ gives $6+s\in[7,11]$ and reaches
$9$ with the interval. With only magnitudes $0,6$, all centered logs
lie in $\{0,6,12\}+[-2,2]$ modulo $18$, which misses $9$. This is the
odd subgroup case with a factor of residue $7$ or $11$.

In the remaining cases compatible with failure, each $s\le2a_2+1$.
Adding $\{-s,0,s\}$ to $[-R,R]$ gives $[-R-s,R+s]$ whenever
$s\le2R+1$, since the three translated intervals overlap or abut.
The resulting interval is $[-(2+B+N),2+B+N]$, which misses $9$ modulo
$18$ exactly when $B+N\le6$. Since $B-N\equiv0\pmod{18}$ by
$V\equiv1\pmod{19}$, this forces $B=N\le3$. Conversely these budgets
give an absolute bound of $8$ on every centered log. The odd case with
all factors of residue $1$ is included in both criteria.

## Joint restrictions and witnesses

Use the five surviving residues from [the fixed-19 analysis at
`7f3e76b`](SierpinskiFixed19Structure.md). For $p\equiv7,11\pmod{19}$,
$Q$ must be odd with prime factors in $\{1,7,11\}$. For $p\equiv1$ it
may have either fixed-19 failure pattern. For $p\equiv2,10$, its signed
sums obey $B_Q,N_Q\le3$ and $B_Q-N_Q=1,-1$, respectively. Since
$V=19Q-18$, both quotients have the same parity and their gcd is $1$
when odd and $2$ when even ($Q\equiv1\pmod3$).

For odd $t$, the only possible pairs $(v_2(Q),v_2(V))$ under both failures
are $(2,1),(1,2),(3,1),(1,3)$, with $(3,1)$ excluded at $p\equiv10$.
Indeed $t\equiv5\pmod{16}$ gives $16\mid Q$ and the literal Type I
divisor $2048$. At $t\equiv7\pmod{16}$, $16\mid V$ gives the reciprocal
pair $(32,V/16)$. At $t\equiv13\pmod{16}$ and $p\equiv10\pmod{19}$,
$8\mid Q$ and $1024$ is a literal Type II divisor. The remaining odd
classes yield the displayed valuation pairs. For even $Q$ at $p\equiv7$
or $11$, literal Type I divisors are $32Q$ and $Q/2$, respectively.
Also, $25\mid Q$ gives the literal Type I divisor $1250$, and $25\mid V$
gives the reciprocal pair $(25,2V/25)$.

Write $W=(29p+1)/30=1+269178t$. The first condition of
[`FurtherResidual`](SierpinskiOffset29Residual.lean) requires all
divisors of $W$ to have allowed residues from
[`SierpinskiOffset29.lean`](SierpinskiOffset29.lean); a forbidden divisor
gives the factor-pair witness there. The identity $58V-57W=1$ gives
$\gcd(V,W)=1$. The second condition excludes $43\mid p+29$ by the
normal-form pair $(1,86)$ at offset 29.

The third condition and the six templates in
[`SierpinskiFiveCofactor.lean`](SierpinskiFiveCofactor.lean) leave
$t\not\equiv2\pmod5$ or $t\equiv12\pmod{75}$. In the latter branch
$p\equiv21\pmod{25}$ and $v_5(V)=1$, so reciprocal failure requires
$B=N\in\{2,3\}$. Two short Type I certificates eliminate this whole
branch at $p\equiv10,11\pmod{19}$. They extend the rows
$t/6\equiv2,17\pmod{95}$ to the corresponding cases with odd $t$ as well.

| $p\bmod19$ | $a$ | $w$ | $k$ | $m=5wa$ | $c$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 35 | 19 | 1119 | 3325 | 104 |
| 11 | 95 | 1 | 69 | 475 | 654 |

In both rows $ma+1=kc$ and $m\mid p+c$ by the congruences modulo 25
and 19, with $p\equiv1\pmod7$ for the first row. Thus
$b=(kp+1)/m$ is a positive integer, $5wab=kp+1$ and
$a+b=k(p+c)/m$.

## Small shifts and the three denominators

For positive integers $r,h,d$ suppose $d\mid hp+r$ and $5rh\mid d+1$. Put $s=(hp+r)/d$ and $w=(d+1)/(5rh)$.
Since $d\equiv-1\pmod h$, we have $s\equiv-r\pmod h$. Thus
$k=(r+s)/h$ is a positive integer and $(d+1)s=hp+r+s$ gives
$5wrs=p+k$. The three denominators are $wrs,pwhr,pwhs$. Their
reciprocals sum to
$$
\frac{ph+r+s}{pwh rs}=\frac{p+k}{pwrs}=\frac{5}{p}.
$$
This is the divisor interface of
[SierpinskiDivisorSwap](SierpinskiDivisorSwap.lean), with the
fixed-$w$ identity also used in
[SierpinskiVariableOffset](SierpinskiVariableOffset.lean).
[SierpinskiSmallDivisorSource](SierpinskiSmallDivisorSource.lean)
shows that for $1\le a\le4$, all positive $r,h$ for a divisor
of $p+a$ reduce to testing $d\mid p+a$, $5a\mid d+1$. The direct
choice is $(r,h)=(a,1)$. For a divisor of $ap+1$ the test is
$d\mid ap+1$, $5a\mid d+1$, with $(r,h)=(1,a)$.

For the reciprocal test at a gap $g$, put $X=(gp+1)/5$.
If $ab\mid X$ and $g\mid a+b$, let $w=X/(ab)$ and $h=(a+b)/g$.
The denominators $pX,wha,whb$ give $1/(pX)+g/X=5/p$.
Equivalently, when $\gcd(g,X)=1$, one can certify or exhaust
this first denominator with $D\mid X^2$, $g\mid X+D$.
The other terms then have denominators $(X+D)/g$ and
$(X+X^2/D)/g$. The product identity in
[SierpinskiFixedDenominator](SierpinskiFixedDenominator.lean)
proves the converse for this first denominator.

## Exact prime surviving the two gap-19 tests

For $t=7759878$ the prime is $p=2160815627881$.
The [checker](sierpinski_check_reciprocal19.py) verifies full
factorizations with recursive Lucas certificates, using trial division
at the leaves. It verifies a composite head with all prime factors
$1\bmod 4$ and checks the pair-cofactor shortcuts and all 872 rows.
The applicable pairs are $6,14,21$, with 179 rows in total.

The two gap-19 quotients factor as $Q=5\cdot21608156279$ and
$V=373\cdot5503417819$, with weights $(1,2)$ and $(3,3)$.
Exhausting the square divisors gives failure at both first denominators.
The same prime misses the gap-29 lookup, satisfies all three
`FurtherResidual` conditions, and has no split with first denominator
$(p+29)/5$. Its reciprocal gap-29 first denominator does split, with
square divisor $2039796020$. The ordinary gap-34 first denominator
also splits, with divisor $61$.

Here is one offending prime factor for each failed test among the
[twelve quotients](SierpinskiTwelveQuotients.lean), in the order
used by the checker. Tests 1, 2 and 9 pass.

| Test | Quotient | Offending prime |
| ---: | :--- | ---: |
| 3 | $(p+9)/10$ | 43 |
| 4 | $(9p+1)/10$ | 41 |
| 5 | $(p+14)/15$ | 233 |
| 6 | $(14p+1)/15$ | 47 |
| 7 | $(5p+1)/6$ | 439 |
| 8 | $(20p+1)/21$ | 263 |
| 10 | $(p+20)/21$ | 58403 |
| 11 | $(p^2+5)/6$ | 43 |
| 12 | $(p^2+20)/21$ | 5399175583 |

Of the five small sources above, $p+1$ and $2p+1$ give no qualifying
divisor. The sources $p+2$, $p+3$ and $3p+1$ give divisors
$32701479$, $194$ and $18899$, respectively. For instance $d=194$
gives the denominators $(434390770554,84271809487359,
312879455206784305405358)$ by the displayed Type II formula.
The checker verifies the sum for all three divisors.

```sh
python3 -B research/sierpinski_check_reciprocal19.py
```
