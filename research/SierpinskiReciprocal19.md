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
