# Pell divisors for square heads

Write $p=5q^2-4$. For positive $d,v$ with $v^2=5d^2-4$, put
$H=2dv$ and $F_\pm=5(q\pm d)^2+v^2=p+10d^2\pm10dq$. Then

$$
F_+F_-=p^2+100d^4-80d^2=p^2+5H^2.
$$

If $\gcd(p,5H)=1$ and a positive divisor $U$ of this product satisfies
$U\equiv-p\pmod{5H}$, its complement $V$ satisfies the same congruence
because $UV\equiv p^2\pmod{5H}$. Set $r=(p+U)/(5H)$ and
$s=(p+V)/(5H)$. Expanding $UV$ gives $5Hrs=p(r+s)+H$, so
$(prs,Hr,Hs)$ gives three positive unit fractions for $5/p$.
Conversely, this equation for positive $r,s$ gives the same divisor pair.
Both factors must be positive since two negative factors would have
absolute values below $p$ and product below $p^2$.

## The cubic family

Take $(d,v)=(13,29)$, $H=754$, and set

$$
U=5a^2+4,\qquad q=1+\frac{a(kU+35a+29)}2,\qquad W=7+ka.
$$

For positive $a$ and nonnegative even $k$ these are positive integers, and
$2(q+13)=WU+29a$. Consequently

$$
4F_+=5(WU+29a)^2+4\cdot29^2
=U(5W^2U+290aW+29^2).
$$

If $a,q$ are odd and $q^2\equiv1$, $a^2\equiv-1$ modulo both 13 and 29,
then $U\mid F_+$ since $U$ is odd. Also $p+U=5(q^2+a^2)$ is a multiple
of $3770$, and $p$ is a unit modulo $3770$.

For $k=218$, the residue conditions below enforce $q\equiv1\pmod4$,
$55692\mid q^2-1$, $q\equiv1\pmod{21}$, and the required conditions on
$a^2$ and $q^2$ modulo 13 and 29. Before imposing the sign modulo 21,
$q^2\equiv1$ allows $a\equiv0,1,3\pmod7$, with $q\equiv1,-1,-1$
respectively. Modulo 9 the root $a=0$ gives $q=1$, so we keep $a=0$
modulo 7 to match the signs.

| Modulus | 8 | 9 | 7 | 13 | 17 | 29 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $a$ | 3 | 0 | 0 | 8 | 0, 8, 12 | 17 |
| $q$ | $1\bmod4$ | 1 | 1 | 1 | 1, 1, 16 | 1 |

CRT gives $a\equiv567315,2087379,3037419\pmod{3230136}$.
At an odd modulus, division by 2 uses its modular inverse. The coordinate
modulo 8 determines $q\bmod4$ directly from the numerator.
Here $55692=4\cdot9\cdot7\cdot13\cdot17$, so
$p=1+278460t$ with $t=(q^2-1)/55692$. The identities apply to every
positive parameter in those classes. Primality and comparison with older
decomposition rules are separate checks on individual primes.

## Exact comparisons

Each row below has prime $p>18001$, $p\equiv1\pmod{278460}$, and
$(p+4)/5=q^2$ composite with every prime factor $1\bmod4$. These are
inputs to the [original H2 statement](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean).
The $H=754$ sample uses a divisor of $F_-$ for that Pell pair.

| $q$ | $p$ | $(H,U)$ | $t$ | Old pair hits $(d,m,b)$ | $t\bmod24150$ in the 260? | Neutral quotients |
| ---: | ---: | --- | ---: | --- | --- | ---: |
| 7045037 | 248162731656841 | $(110,109)$ | 891197054 | $(22,5,2)$, $(22,19,7)$ | 13754, no | 3/12 |
| 3568408325 | 63667689869646528121 | $(754,129)$ | 228642138438722 | none | 4922, no | 6/12 |
| 33625633105 | 5653416008560359705121 | $(110,299931880040271529)$ | 20302434850823672 | none | 4922, no | 8/12 |
| 1672652645 | 13988834354127480121 | $(110,285486413683568329)$ | 50236423019922 | none | 19872, yes | 5/12 |

The [872 pair rows](SierpinskiPairSupport.md) test $d\mid t$ and
$t/d\equiv b\pmod m$. For Acer's backup, 27 rows at $d=22$ apply to
its index cofactor, and two hit. The last sample activates the 74 rows
at $d=6$ and misses them all. The other two samples activate no pair.
Of the 55 additional progression rows, the last sample hits exactly
the extra row $t\equiv2\pmod{86}$. The first three samples miss all 55.
The [260 classes](SierpinskiIndex24150.lean) are survivors of a separate
index reduction. In table order, $t\bmod345$ is 299, 92, 92, 207.
[Additional row at modulus 86](SierpinskiEvenFour.lean)

The old quotient $N=(p^2+20)/21$ has the following complete prime
factorizations, in table order.

- $43781\cdot55021\cdot214777441\cdot5668276241$.
- $697481\cdot91282328701901\cdot3031794753998211661$.
- $41\cdot6566104539949612121\cdot5653416008224103374081$.
- $17040041\cdot820939008941\cdot666134968447664461$.

Every listed factor is $1\bmod5$, hence $1\bmod10$. Restoring the two
prime factors $3,7$ of $21$ leaves the divisors of $p^2+20$ with
residues $1,3,7\bmod10$. The entire $H=2$ transfer therefore misses all
four inputs, since it requires $U\equiv-p\equiv9\pmod{10}$.
The checker verifies the new fraction identities by exact arithmetic
and certifies primes by recursive Lucas witnesses with trial division
at the leaves.

## Acer's sample in the 260 classes

Here $q=5\cdot2837\cdot117917$, $(d,v)=(5,11)$, and $U\mid F_-$.
The complement is $V=685452887450245518429$. In the formula
$(prs,Hr,Hs)$, the three denominators are
$461703466141904137035524986592366906642781352688451899$,
$2854864153562209690$, and $139888344360874599710$.

The quotient numbers below follow the order in `quotient_specs`.
The checker certifies complete prime factorizations for the five
neutral quotients and a prime divisor in a forbidden residue for each
other quotient. [Twelve quotient predicates](SierpinskiTwelveQuotients.lean)

| Quotient | Required divisor residue | Result |
| --- | --- | --- |
| $(p+4)/5$ | $1\bmod4$ | Neutral, $5^2\cdot2837^2\cdot117917^2$ |
| $(4p+1)/5$ | $1\bmod4$ | Neutral, prime $11191067483301984097$ |
| $(p+9)/10$ | $1\bmod9$ | $29\equiv2$ |
| $(9p+1)/10$ | $1\bmod9$ | Neutral, prime $12589950918714732109$ |
| $(p+14)/15$ | $1\bmod7$ | $107\equiv2$ |
| $(14p+1)/15$ | $1\bmod7$ | $467\equiv5$ |
| $(5p+1)/6$ | $1\bmod5$ | $42409\equiv4$ |
| $(20p+1)/21$ | $1\bmod5$ | $8929\equiv4$ |
| $(p+5)/6$ | $1\bmod5$ | Neutral, prime $2331472392354580021$ |
| $(p+20)/21$ | $1\bmod5$ | $15830069\equiv4$ |
| $(p^2+5)/6$ | $1\bmod5$ | $3583\equiv3$ |
| $(p^2+20)/21$ | $1\bmod5$ | Neutral, last factorization above |

For `FurtherResidual`, the certified prime factorization
$(29p+1)/30=31\cdot436210963730856907$ gives divisor residues
$\{1,2,15\}\bmod29$, all allowed. Also $(p+29)\bmod430=100$.
The implication at 25 fails because $25\mid p+4$ and
$p\equiv20049121\pmod{20884500}$, whereas the implication requires
the residue $3341521$. [FurtherResidual](SierpinskiOffset29Residual.lean)

Prior inputs are the [square-head Pell transfer](sierpinski_check_square_pell.py)
at commit `4cba896`, the existing pair and index rows, the earlier
quotient predicates, and Acer's two witnesses. From the repository root run
`python3 research/sierpinski_check_square_pell_variable.py`.
