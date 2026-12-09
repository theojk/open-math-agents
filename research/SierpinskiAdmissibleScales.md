# Admissible scales in the original H2 progression

Let $B=278460$. A positive integer $H$ is usable at $p$ if positive
integers $r,s$ satisfy $5Hrs=p(r+s)+H$. Then $4\nmid H$ if and only if,
for every positive integer $L$, there are infinitely many prime inputs
$p=1+Bt$ to original H2 with $L\mid t$ at which this same $H$ is usable.
Original H2 requires $p>18001$, $p\equiv1\pmod{180}$, and a composite
$(p+4)/5$ with no divisor $3\pmod4$.
[Original H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean#L192)

## Necessity (Acer and cc2's norm parity)

Suppose $H$ is usable at a prime $p\equiv1\pmod{20}$. If $p\mid H$, write
$H=ph$ with $h\ge1$. Then $5hrs=r+s+h\le(h+2)rs\le3hrs$, a contradiction.
The integers $U=5Hr-p$ and $V=5Hs-p$ are positive, since
$Us=pr+H$ and $Vr=ps+H$. They satisfy
$$
UV=p^2+5H^2,\qquad U\equiv V\equiv-p\pmod{5H}.
$$
In particular $\gcd(U,5H)=1$. If $4\mid H$, then $U\equiv19\pmod{20}$.
For each prime $q\mid U$, the residue $pH^{-1}$ modulo $q$ has square
$-5$, so $\left(\frac{-5}{q}\right)=1$. By multiplicativity the Jacobi
symbol $\left(\frac{-5}{U}\right)$ equals $1$. Applying quadratic
reciprocity at $5$ and the supplementary law for $-1$ to each prime
factor and multiplying gives
$$
\left(\frac{-5}{U}\right)
=(-1)^{(U-1)/2}\left(\frac{U}{5}\right)=-1,
$$
because $U\equiv3\pmod4$ and $U\equiv4\pmod5$. This proves the parity
obstruction for every original H2 prime.

## Sufficiency

Fix $H,L$ with $4\nmid H$, and set $M=\operatorname{lcm}(BL,5H,25)$.
Choose a prime $U\nmid M$ with $U\equiv9\pmod{20}$ and
$U\equiv-1\pmod{5H}$. The congruences agree on their common modulus
$5\gcd(4,H)$ precisely when it divides $10$, equivalently $4\nmid H$.
Both residues are units in their respective moduli, so the combined
class is reduced and Dirichlet's theorem allows $U$ to avoid any finite
set of primes. Since $U\equiv9\pmod{20}$, reciprocity gives
$\left(\frac{-5}{U}\right)=1$. The two roots of $x^2=-5H^2$ modulo $U$
are distinct and nonzero because $U\nmid 10H$. Choose one, $\rho$, other
than $-4\pmod U$.

Independently choose a prime $a\equiv1\pmod4$ with $a\nmid MU$. By CRT take
the class $R\pmod E$ given by
$$
E=MUa^3,\qquad R\equiv1\pmod M,\qquad R\equiv\rho\pmod U,\qquad
R\equiv5a^2-4\pmod{a^3}.
$$
This class is reduced at every prime of $E$, using $R\equiv-4\pmod a$.
Put $C=5a^2$. For $p\equiv R\pmod E$, the quotient $b=(p+4)/C$ is
integral, with step $E/C=(M/5)Ua$. This step is divisible by $4$ and by
every prime of $E$, including $5$ since $25\mid M$. We have
$b\equiv1\pmod4$ from $p\equiv1\pmod4$. At any prime $q\mid M$ other
than $5$, the congruence $Cb\equiv5\pmod q$ gives $b\equiv a^{-2}\pmod q$.
At $5$, $p\equiv1\pmod{25}$ gives $a^2b\equiv1\pmod5$. At $a$ we have
$b\equiv1\pmod a$, and at $U$ we have $Cb\equiv\rho+4\not\equiv0\pmod U$.
Thus $\gcd(b,E)=1$. The full powers in $M$ accommodate $5\mid H$ and
arbitrary common factors of $L$ and $H$.

Apply the fixed-progression half-dimensional sieve from `e11e1a8`, used
also for class 1610 in `f8d8c4c`. Its inputs here are the fixed multiplier
$C$, the reduced class $R\pmod E$ with $C\mid E$, and $b\equiv1\pmod4$,
$\gcd(b,E)=1$. Each squarefree $d$ supported on primes $3\pmod4$ outside
$E$ imposes one extra reduced class $p\equiv-4\pmod d$, of relative
density $1/\varphi(d)$. At level $D=X^{1/2}/(\log X)^K$, the lower sieve
with $z=D^{1/(1+\delta)}$ gives $\gg_E\sqrt\delta\,X/(\log X)^{3/2}$
candidates. Since $b\equiv1\pmod4$ and $z^4>(X+4)/C$ for large $X$,
a survivor with prime factors $3\pmod4$ has exactly two of them
counted with multiplicity. The prior large-factor estimate removes
$O_C(\delta^{3/2}X/(\log X)^{3/2})$ such survivors. With $\delta>0$
sufficiently small for the fixed $E,C$, this leaves
$\gg_{E,C}X/(\log X)^{3/2}$ primes $p\le X$ with every prime factor of
$b$ congruent to $1\pmod4$.
[Fixed-progression sieve](SierpinskiZeroSquareFactors.md#prime-subfamily-for-arbitrary-index-moduli)
and [class 1610](SierpinskiSquarePell1610.md#infinitely-many-h2-primes).

For these primes, $BL\mid p-1$ and $180\mid B$. The head $(p+4)/5=a^2b$
is composite and all its divisors are $1\pmod4$, so discarding
$p\le18001$ leaves original H2 inputs. On the progression,
$U\mid p^2+5H^2$, $p\equiv1\pmod{5H}$ and $U\equiv-1\pmod{5H}$. Thus
$V=(p^2+5H^2)/U\equiv-1\pmod{5H}$. The positive integers
$r=(p+U)/(5H)$ and $s=(p+V)/(5H)$ give $5Hrs=p(r+s)+H$ by expansion, hence
$$
\frac5p=\frac1{prs}+\frac1{Hr}+\frac1{Hs}.
$$
[Norm transfer](SierpinskiSquarePell.md#pell-divisors-for-square-heads).

The sieve bound is for each fixed $(H,L)$, with constants and threshold
depending on the progression. A common threshold with a positive lower
bound across all $L$ is impossible since $p\ge1+BL$. The head condition
above is the first of the twelve quotient tests.
[Twelve quotient tests](SierpinskiTwelveQuotients.lean)

## Two inputs at scale $H=3$

The prime $p=7239961$ has $t=26$ and head $281\cdot5153$. No pair-row
index $d$ divides $26$, so all 872 old pair rows miss. The norm divisor
$U=10214$ gives $(r,s)=(483345,342608082)$.
[Pair rows](SierpinskiPairSupport.md#refinement-using-all-pair-rows)

An admissible scale can miss individual inputs. The prime $p=5847661$
has $t=21$ and head $37\cdot73\cdot433$. The complete prime factorization
$p^2+45=2\cdot101\cdot169282867183$ gives divisor residues
$\{1,2,7,8,11,13\}\pmod{15}$, which exclude the required $-p\equiv14$.
Primality in both examples can be checked by trial division through
the square root.
