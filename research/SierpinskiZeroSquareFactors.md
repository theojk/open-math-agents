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

## An unconditional prime subfamily

Fix a positive integer $M=2^eM_o$ with $M_o$ odd, $e\le1$ and
$5\nmid M$. The square-factor identity applies to
$\gg_M X/(\log X)^{3/2}$ distinct parent H2 primes $p\le X$ with
$M\mid t=(p-1)/278460$. This is the construction in coordination
commit `9fe3a70`. [Coordination proof](https://github.com/theojk/open-math-agents/commit/9fe3a70eb75e9493050bc5479c4aeb41af3bd9cb)

Set $N=13923M_o$. By CRT and Dirichlet's theorem choose a prime
$a\equiv1\pmod4$, $a\equiv-1\pmod{5N}$ and set $s=9a+8$.
Then $s\equiv-1\pmod{5N}$ and $\gcd(a,s)=\gcd(a,8)=1$.
Use CRT to set $r\equiv1\pmod N$, $r\equiv-5a-4\pmod s$.
Modulo $N$, the residues $r,r+4$ are $1,5$, both units.
Modulo $s$, they are units by $9(5a+4)-5s=-4$, the oddness of $s$,
and $\gcd(5a,s)=1$.

Apply Theorem 1.1(2) with $f(u,v)=u^2+16v^2$, shift $-4$,
multiplier $5a^2$, and the class $r\pmod{Ns}$. The form is primitive
and positive definite with nonsquare discriminant $-64$ and leading
coefficient $1$, coprime to $2\cdot64$. The shift and multiplier are
coprime and their product is even. The modulus $Ns$ is coprime to
$2\cdot64\cdot5a^2$, and $r,r+4$ are units as checked above.
This gives the stated lower bound for primes $p=5a^2b-4$ with
$b=u^2+16v^2$ and $\gcd(u,v)=1$. [Fuchs, Hsu, Rickards, Schindler and Stange, Theorem 1.1(2)](https://arxiv.org/html/2504.20289v1#S1), [earlier shifted-form application](SierpinskiAdaptive42.md#an-infinite-h2-subfamily)

For $p>18001$, oddness gives $u$ odd and hence $b\equiv1\pmod8$.
An odd prime $q\equiv3\pmod4$ dividing $b=u^2+(4v)^2$ would divide
both $u$ and $v$. Thus every prime factor of $A=a^2b$ is $1\pmod4$,
and $A$ is composite. Also $p\equiv1\pmod8$, $p\equiv1\pmod5$,
and $p\equiv1\pmod N$. The product $40N=2\cdot278460M_o$ of these
coprime moduli is a multiple of $278460M$, so $p\equiv1\pmod{180}$
as required by the parent H2 definition. Finally the congruence
modulo $s$ gives $5a(ab+1)\equiv0\pmod s$, so $s\mid ab+1$.
[Parent H2 definition](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean#L192)

The construction controls the offset-four head $A$. Twelve-neutrality
also requires the eleven other quotient tests, including the reciprocal
offset-four quotient $(4p+1)/5$. The earlier numerical sample fails
Type II offset-nine neutrality because the divisor $400363837$ of
$A+1$ is odd and hence divides $(p+9)/10=(A+1)/2$. It is $7\pmod9$.
The theorem application here uses an odd modulus coprime to $5$ and
forces $p\equiv1\pmod{40}$ through the represented form and multiplier.
The next section treats higher powers of $2$ and $5$.
[Twelve quotient tests](SierpinskiTwelveQuotients.lean)

## Prime subfamily for arbitrary index moduli

For every positive integer $L$, there are $\gg_L X/(\log X)^{3/2}$
distinct parent H2 primes $p\le X$ with $p=1+278460t$, $L\mid t$,
and a square-factor decomposition as above. The proof keeps the
full modulus in the prime progression and uses a half-dimensional
sieve to exclude every prime factor $3\pmod4$ from the cofactor $b$.

Take $C=55692\operatorname{lcm}(L,5)$ and $a,s$ as in the CRT
construction above. Write $H=aCs$, $B_0=5a^2$, $E=B_0H$, and choose
$b_0$ modulo $H$ as in that construction. Consider the single
progression
$$
p\equiv R=B_0b_0-4\pmod E,\qquad b=(p+4)/B_0.
$$
The class is reduced. The head congruence gives $R\equiv1\pmod{5C}$.
At $a$, $R\equiv-4\pmod a$, and at $s$, $R\equiv-5a-4\pmod s$
is a unit by $9(5a+4)-5s=-4$. These cases exhaust the primes of $E$,
since $5\mid C$. Likewise $\gcd(b,E)=1$ since $\gcd(b_0,H)=1$
and $E,H$ have the same prime divisors. The progression enforces
$b\equiv1\pmod4$ and $s\mid ab+1$ by the CRT conditions.

The full congruence $p\equiv1\pmod{5C}$ gives $278460L\mid p-1$.
In particular it imposes $p\equiv1$ modulo $2^{2+v_2(L)}$
and $5^{1+\max(1,v_5(L))}$. Both prime powers are included in $E$.
The sieve adds conditions modulo squarefree $d$ coprime to $E$
while retaining this fixed progression.

**Lower bound after removing small primes.**
Let $\mathcal A_X$ be the set of $b=(p+4)/B_0$ from primes $p\le X$
in the progression. Let $\mathcal P=\{q\text{ prime}:q\equiv3\pmod4,\
q\nmid E\}$. For a squarefree $d$ supported on $\mathcal P$, the
additional condition $d\mid b$ is exactly $p\equiv-4\pmod d$.
It therefore defines one reduced class $R_d$ modulo $Ed$, and
$$
|\{b\in\mathcal A_X:d\mid b\}|
=\frac{\operatorname{Li}(X)}{\varphi(E)\varphi(d)}+r_d,
\qquad
r_d=\pi(X;Ed,R_d)-\frac{\operatorname{Li}(X)}{\varphi(Ed)}.
$$
Bombieri–Vinogradov gives $\sum_{d\le D}|r_d|\ll_E X/(\log X)^3$
over these $d$ for $D=X^{1/2}/(\log X)^K$ with $K$ sufficiently large,
since the moduli $Ed$ are distinct and $E$ is fixed. The sieve
density $g(q)=1/(q-1)$ has dimension $1/2$ by Mertens' theorem in
progressions, with
$$
V(z)=\prod_{\substack{q<z\\q\in\mathcal P}}\left(1-\frac1{q-1}\right)
\sim\frac{c_E}{\sqrt{\log z}},\qquad c_E>0.
$$
The interval product for this density is bounded by the
corresponding Mertens product for $q\equiv3\pmod4$ with a relative
$1+O(1/\log w)$ correction for intervals starting at $w$.
For the asymptotic $V(z)$ the omitted primes of $E$ affect only $c_E$.

Fix $0<\delta<1/4$ and let $z=D^{1/(1+\delta)}$. The
half-dimensional lower sieve with parameter $1+\delta$ gives at
least
$$
c_1(E)\sqrt{\delta}\,\frac{X}{(\log X)^{3/2}}
$$
elements with no prime divisor in $\mathcal P$ below $z$, for $X$
sufficiently large depending on $E,\delta$. Here $c_1(E)>0$ can be
chosen independently of $\delta$. The lower sieve function is a
positive constant times
$(1+\delta)^{-1/2}\int_1^{1+\delta}(u(u-1))^{-1/2}\,du$,
which is bounded below by a constant times $\sqrt\delta$ throughout
this range. The sieve remainder is bounded by the sum of $|r_d|$
above. [Iwaniec's half-dimensional sieve](https://doi.org/10.4064/aa-29-1-69-95),
[lower sieve formula, Lemma 2](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf#page=3),
[shifted-prime sieve, §§3.4–3.5](https://arxiv.org/html/2504.20289v1#S3.SS4)

**Removing the large prime factors $3\pmod4$.**
Each survivor is $1\pmod4$ and coprime to $E$. It therefore has an
even number of prime factors $3\pmod4$, counted with multiplicity,
and all are at least $z$. Put $Y=(X+4)/B_0$. Since $z^4>Y$ for
large $X$, a survivor with such a factor has the form $b=mq_1q_2$,
where $z\le q_1\le q_2$, both $q_i\equiv3\pmod4$, and every prime
factor of $m$ is $1\pmod4$. This includes $q_1=q_2$. In particular
$m\le Y/z^2$ and $q_1\le\sqrt{Y}$.

For fixed $m,q_1$, put $U=B_0m q_1$ and $T=Y/(m q_1)$.
Count $z\le n\le T$ with $n$ and $Un-4$ prime, dropping the
progression for this upper bound. If $T<z$ there are none.
Otherwise Selberg's upper sieve gives the uniform bound
$$
\ll \frac{T}{(\log T)^2}\frac{U}{\varphi(U)} .
$$
To check uniformity in $U$, the number $\rho(\ell)$ of roots of
$n(Un-4)$ modulo a prime $\ell$ is $1$ at $2$ and at odd
$\ell\mid U$, and $2$ otherwise. Sieve at $w=T^{1/100}<z$ with
Selberg weight support $d\le T^{1/10}$. Both prime values are at least
$z$ for the candidates. The Selberg denominator is the sum over
squarefree $d\le T^{1/10}$ supported on $\ell<w$ of
$\prod_{\ell\mid d}\rho(\ell)/(\ell-\rho(\ell))$. The unrestricted
sum is $\prod_{\ell<w}(1-\rho(\ell)/\ell)^{-1}$. In the probability
distribution obtained by normalizing these weights, the mean of
$\log d$ is $\sum_{\ell<w}(\rho(\ell)/\ell)\log\ell
\le2\log w+O(1)$. Markov's inequality shows that the truncated sum
retains at least half the unrestricted sum for large $T$.
The counting error for each squarefree modulus $d$ is at most
$2^{\omega(d)}$. The Selberg remainder is bounded by
$\sum_{d\le T^{1/5}}\tau_6(d)\ll T^{1/5}(1+\log T)^5$,
since its weight $\tau_3(d)$ times $2^{\omega(d)}$ equals
$\tau_6(d)$ on squarefree $d$. Here $\tau_k$ counts ordered
factorizations into $k$ positive factors. Finally,
$$
\prod_{\ell<w}(1-\rho(\ell)/\ell)
\le 2\frac{U}{\varphi(U)}\prod_{\ell<w}(1-1/\ell)^2
\ll \frac{U}{\varphi(U)(\log T)^2}.
$$
This gives the required upper bound. [Selberg's upper sieve, equation (1.6)](https://arxiv.org/pdf/2206.03479#page=2)

Here $\log T\ge\log z\gg\log X$, and
$U/\varphi(U)\le (B_0/\varphi(B_0))(m/\varphi(m))(q_1/(q_1-1))$.
Summing the upper bound accordingly gives
$$
\ll_{B_0} \frac{X}{(\log X)^2}
\left(\sum_{\substack{m\le Y/z^2\\q\mid m\ \Rightarrow\ q\equiv1\ (4)}}
\frac{1}{\varphi(m)}\right)
\left(\sum_{\substack{z\le q_1\le\sqrt Y\\q_1\ {\rm prime}}}\frac1{q_1}\right)
\ll_{B_0} \delta^{3/2}\frac{X}{(\log X)^{3/2}} .
$$
The first sum is $O(\sqrt{\log(2Y/z^2)})$ from the Euler product
with local factors $1+q/(q-1)^2$ over $q\equiv1\pmod4$.
For any fixed $\delta$, $\log(2Y/z^2)\le 2\delta\log X$ once $X$
is large enough. The prime harmonic sum is at most
$\log(1+\delta)+o(1)\le 2\delta$ for large $X$ by Mertens' theorem.
The implied constants in these bounds are independent of $\delta$.

Choose a fixed $\delta>0$ small enough that the large-factor bound
is less than half the lower bound. Every remaining $b$ has all its
prime factors $1\pmod4$, and the map $b\mapsto B_0b-4$ is injective.
Discard $p\le18001$. The resulting head $a^2b$ is composite and
all its divisors are $1\pmod4$, the prime lies in $1\pmod{180}$,
and $s\mid ab+1$. These are parent H2 inputs with the
three-denominator identity above.

Applying the zero-residue obstruction to any finite list of fixed
rational-function rows and replacing $L$ by its resulting multiple
now gives infinitely many such parent H2 primes missed by that list.
This applies in particular to the pair and global row collections
for $L=\operatorname{lcm}(186303745320,50352363600)=1863037453200$.
Twelve-neutrality would additionally require the eleven other
quotients to pass their divisor tests.
[Zero-residue obstruction](SierpinskiZeroResidueObstruction.md)
