# Factor-dependent shifts in the H2 progression with index divisible by 42

Base commit `d9fa49e42679b078fb904744e9a921b7ce4f3790`.
Write $C=2339064$, $p=1+5Cn=5m-4$, and $m=1+Cn$.

## Checkpoints

The three earlier twelve-neutral certificates at
$p=235251638891369101,\ 402349005103501,\ 140641834232155003021$
have respective remainders $5847660,\ 10303020,\ 7518420$ for
$(p-1)\bmod11695320$. The 42 progression requires different examples.
[Earlier certificate 1](sierpinski_twelve_test_example.py),
[earlier certificate 2](sierpinski_further_residual_example.py),
[earlier certificate 3](SierpinskiResidualPrimePairExample.lean).

The divisor calculation below was derived before the search found
$p=11206710827577721$ at $n=958221821$ and $p=11757489444071281$
at $n=1005315754$. The second input gave a failure of every divisor
shift on this progression.

## Using a factor of the head

At $x=m+u$, write $f=5u+4$. The remaining equation is
$f/(px)=1/y+1/z$, so $(fy-px)(fz-px)=(px)^2$.
For prime $p$ and $\gcd(f,px)=1$, the two exact targets are
$d\mid x^2$ with $f\mid x+d$ or $f\mid 5d+1$.
The first target has a reduced Type II pair $r,s$ with
$\gcd(r,s)=1$, $rs\mid x$, and $f\mid r+s$.
These reductions are already proved in
[FixedDenominator](SierpinskiFixedDenominator.lean) and
[HeadShift](SierpinskiHeadShift.lean).

Take $1<a<m$ with $m=ab$. Choosing $a\mid f$ gives
$5x\equiv-4\pmod a$, so $x$ is coprime to the odd number $a$.
To retain $a$ in $x$, choose $u=at$ with $t\ge1$. Then
$x=a(b+t)$ and $f=5at+4$.

**Divisor criterion.** Fix $a$ and a positive integer $\ell$.
There is a reduced pair $(a,s)$ at a positive shift $u=at$
with $a+s=\ell f$ if and only if a positive divisor $s$ of
$\ell p+a$ satisfies
$$
\gcd(a,s)=1,\qquad
\frac{a+s}{\ell}\in 4+5a\mathbb Z_{>0},\qquad
5a\ell\mid\frac{\ell p+a}{s}+1.
$$
Indeed, once $f=(a+s)/\ell=5at+4$, we have
$$
5a\ell(b+t)=\ell p+a+s.
$$
The last condition is equivalent to $s\mid b+t$, and this
divisibility also implies $s\mid\ell p+a$. If $5\nmid s$, the
last condition follows from the other conditions and $s\mid\ell p+a$.
The first two conditions give $\gcd(s,a\ell)=1$, so $s$ cancels
against $5a\ell$. Write $w=(b+t)/s$. The resulting denominators are
$$
(x,y,z)=(was,\ pw a\ell,\ pw s\ell).
$$
The last two reciprocals sum to $(a+s)/(pwas\ell)=f/(px)$.
Any such pair satisfies
$$
t\le \left\lfloor\frac{a+b-4}{5a-1}\right\rfloor,
$$
since $5at+4\le a+s\le a+b+t$. This bounds the shifts with one
reduced factor equal to $a$.

For the first certified prime, $m=5\cdot41\cdot10933376417149$.
Take $a=5,\ \ell=3,\ s=26032$, a divisor of $3p+5$. The criterion
gives $u=1735$, $f=8679$, and $w=17219899858$. This shift is outside
$u\mid m$.

## An infinite H2 subfamily

Let $a>1$ be a prime congruent to $1\pmod8$ and put $s=19a+4$.
Use any such $a$ with $\gcd(a,C)=1$ and
$\gcd(s,5aC(a-4))=1$. If $p=5ab-4$ and $p\equiv-a\pmod s$,
the criterion applies with $\ell=1$ and $t=4$. In fact,
$a+s=20a+4$ and $s\mid b+4$, since
$5a(b+4)=p+a+s$. Thus $u=4a$ and the displayed denominators
give a decomposition. On an H2 head, $u$ is even and $m$ is odd,
so $u\nmid m$ throughout this family.

For each admissible $a$, this construction gives infinitely many
primes in the 42 progression satisfying the parent H2 conditions.
Let $L=(C/8)s$ and choose the class $r\bmod L$ by
$r\equiv1\pmod{C/8}$ and $r\equiv-a\pmod s$. Apply the shifted
primitive quadratic-form prime theorem with
$$
p=5a(j^2+16k^2)-4,\qquad \gcd(j,k)=1,\qquad p\equiv r\pmod L.
$$
The form has discriminant $-64$ and leading coefficient 1.
The shift $-4$ is coprime to $5a$, and their product is even.
The modulus $L$ is coprime to $2\cdot64\cdot5a$.
Both $r$ and $r+4$ are units modulo $L$ by the two CRT residues.
The theorem gives $\gg_a X/(\log X)^{3/2}$ primes up to $X$ in this
class. [Fuchs, Hsu, Rickards, Schindler and Stange, Theorem 1.1(2)](https://arxiv.org/html/2504.20289v1#S1).

For every odd such prime, $j$ is odd and $b=j^2+16k^2\equiv1\pmod8$.
Consequently $p\equiv1\pmod8$. Also $p\equiv1\pmod5$ and
$p\equiv1\pmod{C/8}$, giving $p\equiv1\pmod{5C}$.
An odd prime congruent to $3\pmod4$ dividing $b$ would divide
both $j$ and $k$, contradicting primitivity. Thus every prime
factor of $m=ab$ is $1\pmod4$, and $b>1$ for all sufficiently
large $p$. There are infinitely many admissible $a$ by Dirichlet's
theorem, since every prime $a\equiv1\pmod{5C}$ meets the conditions.
For these $a$, $s\equiv23\pmod C$ and
$\gcd(s,a-4)=\gcd(80,a-4)=1$.

An exact member is $p=20348745744601$, $a=97$, $s=1847$,
$b=41956176793=202437^2+16\cdot7808^2$, and $u=388$.
Here $25\nmid p+4$. The infinitude claim is for the parent H2
conditions. The two inputs from the checkpoint are separately
certified for twelve-neutrality.

## Counterexample to two factor-selection rules

Take the second certified prime $p=11757489444071281$.
Its head is $m=357073\cdot6585482209$, and $p+4\equiv10\pmod{25}$.
Both of the following proposed rules fail on this input.

- Try every positive shift $u\mid m$, and use either target at $x=m+u$.
  There are four shifts. Their squared pivots have $9,729,27,27$
  positive divisors in the order $u=1,357073,6585482209,m$.
  None meets either target, including at $u=m$, which places $x$
  above the midpoint.
- Try every positive shift and ask for a reduced Type II pair with
  one entry equal to a proper factor $a>1$ of $m$. Such a pair
  forces $a\mid u$, and the bound above leaves $3688$ choices
  of $t$ for $a=357073$ and zero for $a=6585482209$.
  Over those shifts, all $88287$ choices of $s\mid b+t$ fail the
  reduced-pair conditions. This exhaustion allows every $\ell$.

The same prime splits at $u=3$ with $d=2$ in the sum target.
Both twelve-neutral inputs also lie in earlier factor-pair cover
rows. Testing the previously verified rows gives four matches for
the first and six for the second. The counterexample concerns the
factor-selection rules on the unrestricted twelve-neutral
progression. [Factor-pair row loader](sierpinski_check_pair_support.py).

## Reproduction and remaining implication

Run `python3 research/sierpinski_check_adaptive42.py` from the
repository root. It uses only the Python standard library. It
verifies the full prime factorizations of all 24 quotients, four
pivot factorizations, and three unit-fraction identities. It proves
primality of the certificate factors by trial division or recursive
Lucas certificates. For the bounded reduced-pair test, it factors
each $b+t$ exactly by sieving through the square root of the
largest integer in the interval and enumerates all positive divisors.
The square-divisor test makes 792 divisor checks against each target.

During discovery, a small-prime sieve on the twelve quotient
polynomials and on $p$ left 4190 indices in $1\le n\le200000000$
using trial primes up to 3000, and 14729 in
$200000001\le n\le3000000000$ using trial primes up to 10000.
The primality screen retained 1738 and 6317, respectively.
Factoring through the twelve quotients gave the two certified
examples above. The checked results depend on the certificates
and bounded exhaustions, independently of those exploratory counts.

To complete the 42 implication, prove that every remaining
twelve-neutral prime in this progression with composite $m$
has a pivot $x=m+u$ and $d\mid x^2$ satisfying one of the two
targets, or give a decomposition by another criterion. The
complete midpoint search can restrict $x$ to the existing bounds.
Closing this progression would settle the $t=42n$ branch in
the index reduction. The other residual triple branches are listed
in the support reduction. [Twelve-quotient implication](SierpinskiTwelveQuotients.lean),
[midpoint search](SierpinskiGapSearch.lean),
[residual index support](SierpinskiPairSupport.md).
