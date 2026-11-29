# Prime support of the residual index

Let $p=1+278460t$ be prime with $t>0$. If $5/p$ lacks a decomposition into
three positive unit fractions, the
[factor-pair reduction](SierpinskiFactoredIndexReduction.lean) supplies
at least one listed pair $d=qr$ dividing $t$. For every such $d$, the
corresponding cover gives a decomposition if $\gcd(t/d,m_d)=1$. Here
$m_d$ is the final modulus from the
[base tables](sierpinski_factor_pair_candidates.json), with $m_{437}=106581090$
from the [37/29 reduction](Sierpinski437Reduction.md) and
[terminal closure](Sierpinski437Extension.md). This uses the pair reduction
from `74ec757` and `4a942ac`, the table audit from `a011079`, and the
$437$ extensions from `7dc7515` and `6352fc3`.

## The support filter

Write $B_d$ for the prime divisors of $m_d$. Each $m_d$ is coprime to $d$, so
if $d\mid t$, then $\gcd(t/d,m_d)>1$ is equivalent to $s\mid t$ for some
$s\in B_d$. Such an $s$ is distinct from $q$ and $r$. All listed pair
endpoints and all $B_d$ lie in

$$U=\{2,3,5,7,11,19,23,29,37,43\}.$$

Thus $S=\{s\in U:s\mid t\}$ must contain at least one listed pair, and
every listed pair it contains must meet the condition $S\cap B_d\ne\varnothing$.
Both the active pairs and their required intersections are determined by $S$,
with arbitrary exponents and arbitrary primes outside $U$.

Exactly **781** of the $2^{10}$ subsets of $U$ pass. They are precisely the
subsets that contain at least one of the following **38 minimal triples**.
Let $C=\{2,3,5,7,11,19\}$. Take all 20 triples from $C$ and add the 18 below.
For each table entry adjoin the prime in the first column to a pair in the
second column.

| Prime | Pairs |
| --- | --- |
| 23 | $(2,3),(2,5),(2,7),(2,19),(3,7),(3,11),(3,19),(5,7),(5,19),(7,19),(11,19)$ |
| 29 | $(3,11),(3,19),(19,23)$ |
| 37 | $(3,19),(5,7),(19,23)$ |
| 43 | $(19,23)$ |

The verifier checks every subset by applying the gcd conditions to its
squarefree product. Independently, it seeds a search with each listed
pair. Whenever a present pair has $S\cap B_d=\varnothing$, every valid
extension must contain some member of $B_d$, so the search branches over
those additions. A valid set ends its branch, and any set containing an
already recorded solution can be pruned when finding minima. The two
methods agree, and the subset scan also checks every superset of a minimum.

Primality of $p$ alone gives no exclusion based on $S$. Set $t\equiv0\pmod q$
for $q\in S$. For $q\in U\setminus S$, choose a nonzero residue of $t$
avoiding $1+278460t\equiv0\pmod q$. The only prime with a single nonzero
residue is $2$, which divides $278460$. The Chinese remainder theorem
therefore gives a class of $t$ for each $S$ in which $p$ is coprime to $\prod U$.
The corresponding progression for $p$ is coprime to its modulus
$278460\prod U$, so Dirichlet's theorem gives primes for every $S$.

## Refinement using all pair rows

An identity row $t/d\equiv a\pmod m$ applies independently of the stage
where it was found. The verifier checks that $\gcd(d,m)=1$ for all 872
rows. For an active pair the row is equivalent to $t\equiv da\pmod m$.
The joint period of the rows and support conditions is $4\prod U$.
For each of the 781 supports, the verifier enumerates CRT choices modulo
$8$ and the other nine primes. It imposes the exact support, excludes
$1+278460t\equiv0\pmod q$ for each $q\in U$, and tests each translated row
as soon as its modulus divides the partial CRT modulus.

The rows and the primality sieve together exclude **80 exact supports**.
In each case, the intersection with $C\cup\{23\}$ is one of the ten sets below,
and membership of $29,37,43$ is unrestricted. The first seven sets are
triples.

| Size | Intersections that give a decomposition for prime $p$ |
| --- | --- |
| 3 | $\{2,3,5\},\{2,7,19\},\{2,11,19\},\{3,5,11\},\{3,5,19\},\{5,7,19\},\{7,11,19\}$ |
| 4 | $\{2,7,11,19\},\{3,5,7,19\},\{3,5,11,23\}$ |

The verifier finds a row-avoiding CRT class for each of these 80 supports
when the primality sieve is omitted. For each of the **701** remaining
supports it finds a row-avoiding class that also passes the sieve. The
inclusion minima of those 701 are the original 38 triples with the seven
displayed triples removed. These **31** triples give a necessary condition.
A counterexample must also pass the exact support filter and the
[earlier quotient tests](SierpinskiTwelveQuotients.lean). A surviving residue
class certifies compatibility with the tests used here. The existence of
a counterexample remains open.

For example, every prime $p$ in this progression with
$\gcd(t,1009470)=30$ has a decomposition. Here
$1009470=2\cdot3\cdot5\cdot7\cdot11\cdot19\cdot23$. The verifier separately
checks that the rows for $d=6,10,15$ cover all 19,278 residues in this
family that meet the primality conditions at these seven primes. This
family has unbounded prime support even with $p$ prime. For any product
$K$ of distinct primes outside $U$, take $t\equiv0\pmod{30K}$ and
$t\equiv2\pmod{1009470/30}$. The resulting progression for $p$ is
coprime to its modulus $278460\cdot1009470\cdot K$, since $p$ is one
modulo $278460$ and $30K$ and $\gcd(1+2\cdot278460,1009470/30)=1$.
Dirichlet's theorem supplies infinitely many prime $p$ in it.

From the repository root, run the three prerequisite table verifiers
and the support verifier with ordinary Python assertions enabled.

```sh
python3 -B research/sierpinski_check_factor_pairs.py
python3 -B research/sierpinski_check_437.py
python3 -B research/sierpinski_check_437_extension.py
python3 -B research/sierpinski_check_pair_support.py
```
