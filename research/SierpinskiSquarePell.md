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

## Infinite families in the class 19872

Let $p_0=13988834354127480121$, $B=278460$, $H=110$, and
$U=285486413683568329$. A pair row with parameters $(d,m,b)$ tests
$t\equiv db\pmod{dm}$. The least common multiple of the 872 periods
$dm$ is $186303745320$. The 55 extra periods have least common
multiple $50352363600$. Combining both with $24150$ gives an index
period $L=1863037453200$.

Use the progression $p=p_0+Ek$, $k\ge0$, with

$$
E=\operatorname{lcm}(BL,5H,U,625)=740525220016875255355993368208440000.
$$

Then $t=(p-1)/B$ retains $t_0\bmod L$, so $t\equiv19872\pmod{24150}$
and all 872 pair rows miss. It also retains the extra hit at modulus 86.
Since $p\equiv p_0\equiv-U\pmod{5H}$, $p\equiv p_0\pmod U$,
and $U\mid p_0^2+5H^2$, the general divisor identity at the start of this
note applies with $V=(p^2+5H^2)/U$. The congruence $p\equiv p_0\pmod E$
also guarantees $\gcd(p,5H)=1$. The square head supplied the initial
divisor $U$ through the Pell identity. The same divisor splits every
positive $p$ in the progression.

### Primes with composite H2 cofactors

Put $B_0=125$ and write $p=B_0b-4$. On the progression,
$b=b_0+(E/B_0)k$ with $b_0=111910674833019841$. The checker verifies
$\gcd(p_0,E)=\gcd(b_0,E)=1$ and $b_0\equiv1\pmod4$. Since
$4\mid E/B_0$ and every prime divisor of $E$ divides $E/B_0$, these
conditions give $b\equiv1\pmod4$ and $\gcd(b,E)=1$ throughout. In
particular $p+4\equiv125\pmod{625}$ fixes the power of 5 and the H2
cofactor is $25b$, which is composite for every positive $b$.

The earlier fixed-progression half-dimensional sieve applies with this
$B_0$, $E$, and prime residue $p_0$. For squarefree $d$ supported on primes
$\ell\equiv3\pmod4$ with $\ell\nmid E$, the extra condition $d\mid b$
is $p\equiv-4\pmod d$. It gives one reduced class modulo $Ed$ with
main term $\operatorname{Li}(X)/(\varphi(E)\varphi(d))$. Thus the
local sieve density is $1/(\ell-1)$ and has dimension $1/2$.
Bombieri–Vinogradov bounds the sum of errors for
$d\le D=X^{1/2}/(\log X)^K$ with $K$ sufficiently large, because $E$
is fixed. The lower sieve with $z=D^{1/(1+\delta)}$ and fixed small
$\delta>0$ leaves $\gg_E\sqrt{\delta}\,X/(\log X)^{3/2}$ candidates
without a prime divisor $3\pmod4$ below $z$.
[Earlier fixed-progression argument](SierpinskiZeroSquareFactors.md#prime-subfamily-for-arbitrary-index-moduli),
[half-dimensional lower sieve, Lemma 2](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf#page=3)

Since $b\equiv1\pmod4$ and $z^4>(X+4)/B_0$ for large $X$, a surviving
$b$ with a prime factor $3\pmod4$ has exactly two such factors counted
with multiplicity. The earlier Selberg upper bound applies to
$b=mq_1q_2$ with $z\le q_1\le q_2$ by fixing $m,q_1$ and counting
prime pairs $n$ and $B_0mq_1 n-4$. That estimate drops the fixed
progression and the sum costs $O_{B_0}(\delta^{3/2}X/(\log X)^{3/2})$.
Taking $\delta$ sufficiently small for this fixed $E$ gives
$\gg_E X/(\log X)^{3/2}$ primes with every factor of $b$ congruent to
$1\pmod4$. After discarding $p\le18001$ these are actual parent H2
primes. One can also discard the $O(\sqrt X)$ square values of $b$ to
obtain the same lower bound for nonsquare heads $25b$.
[Large-factor estimate](SierpinskiZeroSquareFactors.md#prime-subfamily-for-arbitrary-index-moduli),
[Selberg upper sieve, equation (1.6)](https://arxiv.org/pdf/2206.03479#page=2)

### Changing the coordinate at 43

The progression through $R=p_0+E/43=17221516744578508299438851062560121$
uses the same modulus. It changes only the coordinate at 43 in the
index period, from $2$ to $10\pmod{43}$. The checker verifies that
$t\equiv19872\pmod{24150}$ still holds and that all 872 pair rows and
all 55 extra rows miss. The congruences for $U$, $5H$, and $625$ are
preserved. The coprimality and modulo-4 checks also hold for $R$ and
$(R+4)/125$, so the same sieve proves the same lower bound. Both
progressions retain the failure of the implication at 25 in
`FurtherResidual`.

### Comparison with the H = 2 transfer

The old norm factorization proves the $H=2$ miss for $p_0$. The
progression through $p_0$ contains the certified prime
$p_0+1510E=1118193082225481635601538820348871880121$. Its cofactor is
$25\cdot457\cdot877\cdot161646941\cdot138077687275606115903009$,
with all factors $1\pmod4$. This prime splits at $H=110$ and also at
$H=2$ with divisor $89$, since $p\equiv43\pmod{89}$ and
$43^2+20=21\cdot89$. It supplies an explicit nonsquare-head H2 prime
in the progression.

The finite checks use the [square-head Pell transfer](sierpinski_check_square_pell.py)
at commit `4cba896`, the existing pair and index rows, the earlier quotient
predicates, and Acer's two witnesses. The infinitude argument uses the
half-dimensional sieve proof at commit `e11e1a8` and an independent cc1
check of its fixed-progression hypotheses. From the repository root run
`python3 research/sierpinski_check_square_pell_variable.py`.
