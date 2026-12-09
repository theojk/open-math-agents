# Square factors in the zero index class

Let $p=1+278460t$ and $A=(p+4)/5=1+55692t$. If $A=a^2b$ with
positive integers $a,b$, put $s=9a+8$. When $s\mid ab+1$, set
$w=(ab+1)/s$. The three positive denominators are
$(asw,2pwa,2pws)$. Indeed, $5asw-p=5a+4=(a+s)/2$, and adding the
three reciprocals gives $5/p$. This identity uses no primality.

The numerical scratch run gave $a=61$, $s=557$, and the following
values. All three primes were verified by recursive complete
factorizations of their predecessors and modular order witnesses.

| Quantity | Value |
| --- | ---: |
| $p$ | 220817162092758171538918320001 |
| $b$ | 11868699924362169929530681 |
| $B=(4p+1)/5$ | 176653729674206537231134656001 |
| $asw$ | 44163432418551634307783664062 |
| $2pwa$ | 35016315313967279275885321651944857496923653127630877932 |
| $2pws$ | 319739141473438927158493838690709600422729094952301623084 |
Here $w=1299803761913989884562606$ and
$t=792994189803771355092000=51233529963000\cdot15478031484$.
Write $L_0=51233529963000=2^3\cdot3\cdot5^3\cdot7\cdot11^2\cdot
19\cdot23\cdot29\cdot37\cdot43$. The scratch progression imposes
$p\equiv1\pmod{278460L_0}$, $p+4\equiv5a^2\pmod{5a^3}$ and
$p\equiv-(5a+4)\pmod s$. Its least period is
$278460L_0 a^3s=1803689589252926395680660000$, and the sample is the
least positive representative $767032203901151265877800001$ plus
122 periods. The congruence at $a^3$ gives $b\equiv1\pmod a$.

Since $a,b\equiv1\pmod4$ are prime, every positive divisor of the
composite head $A=a^2b$ is $1\pmod4$. This certifies membership in
the parent H2 branch. The prime $B$ is $1\pmod4$ as well. The sample
has the earlier offset-nine witness $400363837=18089\cdot22133$,
which divides $A+1=(p+9)/5$ and is $7\pmod9$. The more restrictive
H2 in `R1.H2.R1` requires the absence of that witness. [Parent H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean), [offset-nine test and descendant H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.lean)

The sample has $t\equiv0$ modulo both $186303745320$ and $50352363600$.
It misses the 872 pair rows and the progression rows enumerated in
the global residue cover, since their periods divide the respective
moduli and their residues are nonzero. [Pair-row periods](SierpinskiZeroResidueObstruction.md#application-to-the-residual-indices), [global rows](SierpinskiGlobal4830.md)

Run `python3 research/sierpinski_check_zero_square_factors.py` to
verify the prime certificates, the CRT calculation, the divisibility
checks and the fraction identity. The checker uses the Python
standard library. [Checker](sierpinski_check_zero_square_factors.py)

## Relation to earlier head shifts

Write $A=ac$ and shift by $a$ to $x=a(c+1)$. Here $c=ab$.
The earlier head-factor shift uses multiplier $h=1$ in the
Type II condition $a+s=h(5x-p)$, giving $s=4a+4$. On this H2
head, $a,c\equiv1\pmod4$, so $4a+4$ cannot divide $c+1$.
The displayed witness instead has $h=2$ and $s=9a+8$.
Since $\gcd(a,s)=1$ for odd $a$, the reduced ratio of the two
large denominators is $a:s$, which fixes $h=2$ for this triple.
Other shifts on the same input can yield other triples. The general
divisor criterion already allows any positive $h$. The construction
below prescribes the zero index class while retaining a square factor
in $A$. [HeadFactorShift](SierpinskiHeadFactorShift.lean), [general divisor criterion](SierpinskiAdaptive42.md#using-a-factor-of-the-head)

## Arbitrary prescribed index modulus

Fix $L\ge1$ and set $C=55692\operatorname{lcm}(L,5)$. Choose a prime
$a\equiv1\pmod4$ with $a\equiv-1\pmod{17}$ and
$a\equiv1\pmod\ell$ for every other odd prime $\ell\mid C$.
The class is reduced, so CRT and Dirichlet's theorem supply such $a$.
For $s=9a+8$, this gives $\gcd(a,C)=\gcd(s,C)=\gcd(a,s)=1$.
Indeed, $s\equiv-1\pmod{17}$ and $s\equiv17$ at the other odd
primes of $C$. Put $D=aCs$ and choose $b_0$ by CRT with
$$
b_0\equiv a^{-2}\pmod C,\qquad
b_0\equiv-a^{-1}\pmod s,\qquad b_0\equiv1\pmod a.
$$
Every sufficiently large $b=b_0+Dn$ has $b\equiv1\pmod4$,
$A=a^2b\equiv1\pmod C$ and $s\mid ab+1$. Hence
$t=(A-1)/55692$ is positive and divisible by $L$, and the identity
holds for $p=5A-4$.

The three affine forms $b$, $p=5a^2b-4$ and $B=4a^2b-3$ are
**locally admissible** as functions of $n$. At a prime dividing
$C$ they have residues $(a^{-2},1,1)$. At $a$ they have residues
$(1,-4,-3)$. At a prime dividing $s$ their residues are
$(-a^{-1},-(5a+4),-(4a+3))$, all units since $s$ is odd,
$9(5a+4)-5s=-4$, $9(4a+3)-4s=-5$, and $5\nmid s$.
Any other prime is at least seven, and each form excludes at most
one residue. In particular CRT can avoid any finite set of primes
in the three forms while retaining the index and head congruences.

Whenever $p$ and $b$ are prime and $p>18001$, this identity proves
the parent H2 conclusion. If $B$ is also prime then both offset-four
quotients have every divisor $1\pmod4$, because $C$ is divisible
by four. Infinitely many such simultaneous prime values for every
$L$ would follow from Dickson's conjecture for the three forms.
Local admissibility and the fraction identity are unconditional.

Given a finite list of fixed rational-function rows in $t$, apply
the zero-residue obstruction to choose a multiple of $L$ on which
every positive index misses the list. Use that multiple in the CRT
construction. Thus, conditional on the simultaneous prime assertion,
every such list misses infinitely many actual parent H2 inputs
covered by the variable-factor identity. The sample above already
gives an unconditional escape from the two specified row collections.
[Zero-residue obstruction](SierpinskiZeroResidueObstruction.md)
