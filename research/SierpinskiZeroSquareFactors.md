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

## An unconditional family of parent H2 primes

Let $M$ be a positive integer with $4\nmid M$ and $5\nmid M$. There are
$\gg_M X/(\log X)^{3/2}$ primes $p\le X$ in the parent H2 branch for
which $p=1+278460t$, $M\mid t$, and the square-factor identity above
gives a decomposition. The estimate holds for all sufficiently large
$X$. It imposes no primality condition on $b$ or on $(4p+1)/5$.

Write $M=2^\epsilon M_o$ with $M_o$ odd and $\epsilon\in\{0,1\}$, and
put $N=13923M_o$. By CRT and Dirichlet's theorem choose a prime $a$
with $a\equiv1\pmod4$ and $a\equiv-1\pmod{5N}$. Set $s=9a+8$.
Both $a$ and $s$ are coprime to $5N$, and $\gcd(a,s)=\gcd(a,8)=1$.
Fix the residue $r\bmod Ns$ given by
$$
r\equiv1\pmod N,\qquad r\equiv-5a-4\pmod s .
$$
The identities $9(5a+4)-5s=-4$ and $\gcd(s,5a)=1$ show that both
$r$ and $r+4$ are units modulo $s$. They are also units modulo $N$,
where their residues are $1$ and $5$.

Apply Theorem 1.1(2) of Fuchs, Hsu, Rickards, Schindler and Stange
with the form $f(u,v)=u^2+16v^2$, shift $-4$, multiplier $5a^2$,
and progression $r\bmod Ns$. The form is primitive, positive definite,
and has discriminant $-64$ and leading coefficient $1$. The shift
is coprime to the multiplier and even. The odd modulus $Ns$ is
coprime to $2\cdot64\cdot5a^2$, and the two unit conditions were
checked above. The theorem supplies the claimed lower bound for
distinct primes $p=5a^2b-4$ with $b=u^2+16v^2$ and $\gcd(u,v)=1$.
[Theorem 1.1(2)](https://arxiv.org/html/2504.20289v1#S1)

Discard the finitely many $p\le18001$. Now $u$ is odd, so
$b\equiv1\pmod8$. Every prime divisor of $b$ is $1\bmod4$.
Indeed, an odd prime $q\equiv3\bmod4$ dividing $u^2+(4v)^2$ would
divide both $u$ and $v$. Thus $A=a^2b$ is composite and every divisor
of $A$ is $1\bmod4$. Also $p\equiv1\pmod8$, $p\equiv1\pmod5$, and
$p\equiv1\pmod N$. Since $40N=2\cdot278460 M_o$, we have
$278460M\mid p-1$, which also gives $p\equiv1\pmod{180}$.
Finally $5a^2b-4\equiv-5a-4\pmod s$ gives $s\mid ab+1$.
This supplies the three positive denominators in the first paragraph.
