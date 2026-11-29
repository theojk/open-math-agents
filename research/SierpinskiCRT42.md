# Structural coverage on the 42 progressions

Write $p=1+11695320n$ for $n>0$. The [42-progression
audit](SierpinskiResidual42.md) leaves four classes
$n\equiv7746,18604,22376,23421\pmod{24035}$ after the projected row and
small-prime tests described there.

For positive $r,h,d$ with $5rh\mid d+1$ and $d\mid hp+r$, set
$w=(d+1)/(5rh)$ and $s=(hp+r)/d$. From $(d+1)s=hp+r+s$,
$h\mid r+s$. Then $k=(r+s)/h$ is positive and $5wrs=p+k$.
Consequently

$$
\frac1{wrs}+\frac1{pwhr}+\frac1{pwhs}
=\frac{ph+r+s}{pwh rs}=\frac5p .
$$

This is the Type II divisor test from [DivisorSwap](SierpinskiDivisorSwap.lean).
The construction applies to arbitrary positive $p$ meeting the
divisibility conditions. In particular it needs no factorization of
$n$, the head $(p+4)/5$, or any of the twelve neutral quotients.

Take $(d,r,h,w)=(299,10,3,2)$. Since $13\mid p-1$, we get
$13\mid3p+10$. Since $11695320\equiv4\pmod{23}$, we have
$3p+10\equiv13+12n\pmod{23}$, which vanishes at $n\equiv20\pmod{23}$.
Thus **299 covers the whole classes $18604$ and $22376$**.

To exhaust one fixed $d$, enumerate $rh\mid(d+1)/5$ and solve
$11695320h n\equiv-r-h\pmod d$. For $d=299$ the possible residues of
$n$ modulo 23 are $5,6,14,20$. The remaining classes $7746,23421$
have residues $18,7$ modulo 23. For $d=399$ the possible residues of
$n$ modulo 19 are $10,12,15$. The four projected classes have residues
$13,3,13,13$ modulo 19. Thus the Type II test with this fixed $399$
has no instance in the four classes.

## Lifts of the two remaining classes

The domain is $n>0$, $p=1+11695320n$, and
$n\equiv7746$ or $23421\pmod{24035}$. Both classes force
$25\mid p+4$. The six templates in
[FiveCofactor](SierpinskiFiveCofactor.lean) cover every such $p$
outside $p\equiv3341521\pmod{20884500}$. Here that exception is
$42n\equiv12\pmod{75}$, equivalently $n\equiv11\pmod{25}$.

Each row lists the lifts still unaccounted for after applying the
listed tests to all lifts of the previous row. The period and residues
are for $n$.

| Tests | Period | Residues still unaccounted for |
| --- | ---: | --- |
| Six five-cofactor templates | $120175$ | $103886$, $119561$ |
| Factor $29$ and the identities below | $6970150$ | $5872286$ |
| Factors $29,43$ and the identities below | $299716450$ | $131334986$, $221946936$ |

The second row covers 115 of the 116 lifts from the first row.
The third covers 41 of the 43 lifts from the second row. Both final
residues project to $7746$ modulo $24035$, so the prime case of the
entire $23421$ class is covered.

The checker uses the following tests on a class $n=a\pmod M$. Write
$P=1+11695320a$ and $S=11695320M$, so that $p=P+Sj$ for $j\ge0$
on the classes in the table.

- For a listed prime $q$ with $q\mid S$, the class is excluded from
  the prime case if $q\mid P$ and $P>q$. For prime $p$, the
  [twelve-quotient reduction](SierpinskiTwelveQuotients.lean) gives a
  decomposition if $q$ divides one of the quotients whose neutrality
  modulus $b$ has $q\not\equiv1\pmod b$. For a quotient with denominator
  $B$, the checker requires $Bq\mid S$ and the numerator at $P$
  divisible by $Bq$. These conditions propagate for both linear and
  quadratic numerators.
- Each Type II row $(d,r,h)$ requires $5rh\mid d+1$, $d\mid hP+r$
  and $d\mid hS$. The formula at the start applies throughout the class.
- Each Type I row $(m,r,d)$ has $5r\mid m$, $d\mid mr+1$, $m\mid P+d$
  and $m\mid S$. Put $k=(mr+1)/d$, $h=(p+d)/m$, $w=m/(5r)$ and
  $s=kh-r$. Then $ms=kp+1$, so $s>0$, $r+s=kh$, and $5wrs=kp+1$.
  The denominators are $(pwrs,whr,whs)$.
- For $430\mid P+29$ and $430\mid S$, put $w=(p+29)/430$. The
  denominators $(86w,3pw,258pw)$ sum reciprocally to $5/p$.
- For each literal factor row $(g,H)$, use $x=(p+g)/5$ or, in the
  reciprocal row, $x=(gp+1)/5$. Require $H\mid x$ everywhere in the
  class, $g\mid S$ and $\gcd(P,g)=1$. For a divisor $u\mid H^2$ and
  $i\in\{0,1,2\}$ put $D=u(x/H)^i$. Thus $D\mid x^2$. The tests
  $g\mid x+D$ and, in the literal case, $g\mid5D+1$ are constant on
  the class because the increment of $x/H$ is divisible by $g$ for
  the rows used. In the first test $x$ is a unit modulo $g$, so
  $g\mid x+x^2/D$. The denominators are
  $(x,p(x+D)/g,p(x+x^2/D)/g)$ in the literal case and
  $(px,(x+D)/g,(x+x^2/D)/g)$ in the reciprocal case. In the second
  test $5x\equiv p\pmod g$ gives $x+pD\equiv0\pmod g$, and $D$
  is a unit modulo $g$. The denominators are
  $(x,(px+x^2/D)/g,(px+p^2D)/g)$.

The finite parameter rows are in the checker. The identity tests
give positive integer denominators on their whole classes. Only the
factor exclusions and twelve-quotient implications use the prime domain.

Run the exact arithmetic verifier from the repository root.

```sh
python3 -B research/sierpinski_check_crt42.py
```
