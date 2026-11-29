# Surviving indices in the 42 progression

Write $t=42n$, $p=1+11695320n$, and $m=(p+4)/5=1+2339064n$.
Two certified inputs survive the twelve quotient tests,
all 872 polynomial rows, and the index and cofactor shortcuts.

| $n$ | $p$ | Prime factorization of $t$ |
| ---: | ---: | --- |
| 263889132256 | 3086267846256241921 | $2^6\cdot3\cdot7\cdot283\cdot29139701$ |
| 20419052905364 | 238807357825161696481 | $2^3\cdot3\cdot7\cdot5104763226341$ |

Their heads are $5\cdot41\cdot229\cdot1184653\cdot11098981$
and $90132461\cdot529903111877$. The certificates give complete
prime factorizations of $t$ and all twelve quotients and certify $p$
and every factor. The factors of each quotient are one modulo the
corresponding modulus, which gives TwelveQuotientsNeutral and the
parent H2 divisor condition. The indices have respectively five
and four distinct prime factors, and ten and six total factors.

For both inputs the verifier tests 179 rows directly on the cofactors
for $d=6,14,21$. The other 693 identities have $d\nmid t$.
The factor counts exclude the prime-index, prime-power, and
small-factor-count shortcuts, and $\gcd(t,43890)=42$.
Each active cofactor is composite and has gcd greater than one
with its pair modulus.

## Projecting the CRT witness

Start with the exact support $\{2,3,7\}$ in the universe from
[133ef40](SierpinskiPairSupport.md). Its checker returns
$t=42\cdot2078088476$ as a CRT representative. For this search it
suffices to hold the support fixed among $2,3,5,7,11,19,23$.
The primes $29,37,43$ cannot activate another pair. Each of $7,3,2$
already blocks the coprime shortcut for $d=6,14,21$, respectively,
and $t/d=(42/d)n$ is composite for every $n>1$.
The period for the resulting support and row tests on $n$ is $24035$.
The CRT representative projects to $22376$ modulo this period.
That residue forces $n\equiv1\pmod5$, making $5$ a proper divisor of $m$.

With this support, the rows and small-prime tests at $2,3,5,7,11,19,23$
for $p$ and all twelve quotients leave exactly
$7746,18604,22376,23421\pmod{24035}$. The verifier checks periodicity
and exhausts the 24035 residues. The two witnesses occur at
$n=22376+24035\cdot10979368$ and $n=18604+24035\cdot849554936$.
The second class leaves $m$ coprime to 5, and the search kept
only composite heads. Discovery sieved these progressions for
unacceptable prime factors up to 10000 and used GNU `factor`
on the remaining quotients. The exact checks use Python alone.

## Restricted and unrestricted shifts

For $x=m+u$ and $f=5u+4$, a Type II witness is a positive
$d\mid x^2$ with $f\mid x+d$. When $\gcd(f,x)=1$, this gives
$f\mid x+x^2/d$. The denominators are $x,\ p(x+d)/f,\ p(x+x^2/d)/f$.
The unrestricted search also tests the Type I target $f\mid5d+1$.
These are the two exact tests at the shifts used here.
[FixedDenominator](SierpinskiFixedDenominator.lean)

For $p=3086267846256241921$, the following shifts work.

| Rule | Shift $u$ | Certificate |
| --- | ---: | --- |
| Divisor shift $u\mid m$ | 5 | Type II with $d=15$ |
| Inherited factor $a\mid m$, $a\mid u$ | 20 | Reduced Type II pair $(5,203)$ with $5+203=2(5u+4)$ |
| Unrestricted | 3 | Type II with $d=70927668013$ and Type I with $d=659351564552$ |

At $u=20$, $u\nmid m$. At $u=3$, $\gcd(u,m)=1$, so that pivot
cannot inherit a proper factor of $m$.

For $p=238807357825161696481$, both restricted rules fail.

- The head is $m=47761471565032339297=ab$, where $a=90132461$
  and $b=529903111877$ are prime. The four divisor shifts are
  $1,a,b,m$. Complete prime factorizations of the pivots give
  2808 divisors of their squares, each of which fails both targets.
- A reduced Type II pair $(A,s)$ with a proper divisor $A>1$ of $m$
  requires $u=Aj$ with $j\ge1$ and $s\mid m/A+j$. Since
  $5Aj+4\le A+s\le A+m/A+j$, one has
  $j\le\lfloor(A+m/A-4)/(5A-1)\rfloor$. The bounds for $A=a,b$
  are 1176 and zero. Factoring $b+1,\ldots,b+1176$ exactly
  and enumerating all divisors checks 32898 choices of $s$.
  Every choice fails $\gcd(a,s)=1$ or $5aj+4\mid a+s$.

The unrestricted shift $u=3$ works for this second input with
Type II divisor $625$ and Type I divisor $1250$. In both examples
the complete pivot factorizations at $u=1,2$ follow by multiplying
the certified $(p+9)/10$ and $(p+14)/15$ by 2 and 3, respectively.
Checking all divisors of their squares against both targets proves
that $3$ is the first successful positive shift. The verifier
checks all six displayed unit-fraction constructions exactly.

## Two residue classes with decompositions

For every $n\equiv647286\pmod{697015}$ with $n>1$, both restricted
Type II constructions from the first input apply. This is the
intersection of the row-avoiding class $n\equiv22376\pmod{24035}$
with $n\equiv6\pmod{29}$. It gives $29\mid m+20$ since
$2339064\equiv11\pmod{29}$. As $3\mid m+5$ and $5\mid m$,
at $u=5$ we have $15\mid x$ and $29\mid x+15$.
Also $m\equiv1\pmod7$, so $5\cdot7\cdot29\mid m+20$.
At $u=20$, put $w=(m+20)/1015$. The pair $(5,203)$ gives
the denominators $(1015w,10pw,406pw)$.

For every $n\equiv42639\pmod{120175}$ with $n>1$, the unrestricted
shift $u=3$ has both divisor certificates from the second input.
This is the intersection of $n\equiv18604\pmod{24035}$ with
$n\equiv14\pmod{25}$. Here $x=m+3=4+2339064n$ is even and
$x\equiv0\pmod{25}$, so both 625 and 1250 divide $x^2$.
Also $x\equiv2\pmod{19}$, hence $19\mid x+625$, and
$19\mid5\cdot1250+1$. Since $5x=p+19$, both tests give
positive integer denominators throughout the class. The two
certified inputs show their respective classes meet twelve-neutral H2.
The restricted-rule failure is proved for the second input.

The earlier examples of [709262b](SierpinskiAdaptive42.md) match
four and six of the polynomial rows, respectively. The second
input here refutes both uniform restricted rules after the
pair-cover exclusions as well.

## Reproduction

Run with Python assertions enabled from the repository root.

```sh
python3 -B research/sierpinski_check_factor_pairs.py
python3 -B research/sierpinski_check_437.py
python3 -B research/sierpinski_check_437_extension.py
python3 -B research/sierpinski_check_residual42.py
```

The first three commands audit the 872 polynomial identities.
The last command uses the [certificate data](sierpinski_residual42_certificates.json)
and the Lucas verification from `709262b`. The factor-count reductions
and pair shortcuts are from [FourFactorReduction](SierpinskiFourFactorReduction.lean)
and [PrimeIndexCover](SierpinskiPrimeIndexCover.lean).
