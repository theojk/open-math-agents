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

## Joint sieve with the prime projections and index lifts

Starting at `7fba2cf`, keep the support conditions and every applicable one
of the 872 rows above. For prime $p=1+278460t$, also impose the following
conditions. The middle and right columns describe the same restriction.

| Modulus | Allowed $p$ residues | Allowed $t$ residues |
| --- | --- | --- |
| 19 | 1, 2, 7, 10, 11 | 0, 7, 8, 12, 14 |
| 23 | 1, 4, 6 | 0, 18, 20 |
| 29 | 1, 2, 5, 6, 8, 11, 15, 18, 21, 22 | 0, 2, 5, 7, 10, 15, 17, 18, 23, 25 |

The modulo 19 input is `mod19_mem_of_no_decomposition` from the
[five-residue proof](SierpinskiFiveResidues.lean). The modulo 29 input is
the `fixed29` exception list from the [pivot proof](SierpinskiPivotResidues.lean)
with $4,7,25$ removed. The modulo 23 cover and the three extra modulo 29
certificates come from the [prime-factor cover checker](sierpinski_check_prime_factor_cover.py).
Its lift tables exclude the following **index** residues.

| Modulus | Excluded $t$ residues |
| --- | --- |
| 115 | 18, 41, 43, 64, 66, 89, 110 |
| 2185 | 202, 432, 1812, 1927 |
| 437 | 411 |

For the entry stored at `LIFT2185[411]`, the Type I certificate uses
$a=161$, $w=19$, $k=454$, $m=5aw=15295$ and $f=(ma+1)/k=5424$.
At $t=411$, $m$ divides $p+f$ and $h=(p+f)/m$ and $b=kh-a$ are positive.
Increasing $t$ by $437$ increases $h$ by $7956$ and $b$ by $454\cdot7956$,
preserving the certificate. The shorter period adds exclusions at $1285$
and $1722$ modulo $2185$ after the modulo 115 sieve. Both already have
zero completions against the pair rows and the prime projections.

Exactly **689 of the 701 exact supports** survive. Their counts at sizes
3 through 10 are $29,109,189,189,117,45,10,1$. The 12 newly covered
supports fall into two families.

| Exact supports removed | Count | Sufficient extra projection |
| --- | --- | --- |
| $\{2,7,11\}\cup E$ for any $E\subseteq\{29,37,43\}$ | 8 | modulo 23 |
| $\{3,7,11\}\cup E$ for any $E\subseteq\{37,43\}$ | 4 | modulo 29 |

The **29 inclusion minima** are the old 31 triples with $(2,7,11)$ and
$(3,7,11)$ removed. There are no new inclusion minima. Indices divisible by
$2\cdot7\cdot11$ must now include at least one of $3,5,23$ in their support.
For indices divisible by $3\cdot7\cdot11$ the corresponding list is
$2,5,19,23,29$. Each extension in these two lists occurs in the sieve.
The full support $U$ survives at $t\equiv0\pmod{4\prod U}$, so this
intersection does not cover all multiples of any triple from $U$.

The exact joint projection of all surviving classes onto
$(t\bmod2185,p\bmod29)$ is below. Write
$A=\{1,2,5,6,8,11,15,18,21,22\}$.

| $t\bmod2185$ | Possible $p\bmod29$ |
| --- | --- |
| 0 | $A\setminus\{22\}$ |
| 342 | 1, 5 |
| 437, 1007 | 1, 5, 15, 18 |
| 805, 920, 943, 1357, 1380, 1515, 1610, 1952, 2047, 2090 | $A$ |
| 1748 | 1, 2, 6, 8, 11, 15, 21 |

In particular, $p\equiv6\pmod{23}$ forces $t\equiv1007\pmod{2185}$
and $p\equiv1\pmod{19}$. For $p\equiv4\pmod{23}$ the possibilities
are $t\equiv342,1515,1952,2090\pmod{2185}$, so $p\bmod19$ is 1 or 2.
The prime projections alone leave 3,884 feasible pairs of an exact support
and a residue modulo $63365=2185\cdot29$. `LIFT115` reduces this to
3,724 and `LIFT2185` to 3,684. Applying the period 437 leaves that
count unchanged. The last 3,684 pairs use 126 distinct residues modulo
63365, described by the table.

### Reproducing the joint sieve

The [joint checker](sierpinski_check_joint_support.py) reuses the old support
checker to recover the 701 inputs. For each support it enumerates compatible
residues modulo 63365, followed by the remaining coprime CRT coordinates
in order of domain size. Grouped row checks fire as soon as the partial
modulus is a multiple of their period. Every pruned branch hits a row
throughout that branch. The CRT coordinates exhaust all classes modulo
$4\prod U=186303745320$, and the earlier traversal independently agrees
on support membership. Every reported completion is checked directly
against the original $t/d$ rows.

The [witness table](sierpinski_joint_support_witnesses.tsv) records one
canonical representative in $[0,4\prod U)$ per exact support. The
`--projections` output gives an exact lookup of the remaining projected
classes **for each support**, with a completion for every entry.

```sh
python3 -B research/sierpinski_check_prime_factor_cover.py
python3 -B research/sierpinski_check_joint_support.py
python3 -B research/sierpinski_check_joint_support.py --witnesses |
  cmp - research/sierpinski_joint_support_witnesses.tsv
python3 -B research/sierpinski_check_joint_support.py --projections
```

Each witness class has positive indices and its progression for $p$
is coprime to its modulus $278460\cdot4\prod U$, so Dirichlet's theorem
supplies primes in the class. These are witnesses of compatibility with
the listed filters only. The twelve quotient conditions, the factor-count
condition and the H2 nonprime-cofactor hypothesis in the
[pair-support reduction](SierpinskiPairSupportReduction.lean) still apply.

## Global restriction modulo 345

Let $t\in\mathbb N$ and suppose $p=1+278460t$ is prime and $5/p$ has no
decomposition. If $23\nmid t$, the `MOD23` rows leave $t\equiv18,20\pmod{23}$.
The excluded class $t\equiv1\pmod{23}$ has $23\mid p$ and starts at
$p=278461>23$. The seven `LIFT115` rows then leave $t\bmod115\in\{20,87,112\}$.
Both tables come from the [prime-factor cover checker](sierpinski_check_prime_factor_cover.py).

Suppose $\gcd(t,345)=1$. The 38-triple theorem leaves only $(2,7,11)$,
$(2,7,19)$, $(2,11,19)$ and $(7,11,19)$, so one of $d=14,22,77$ divides
$t$. The class $20\pmod{115}$ would give $5\mid t$, leaving $87$ and $112$,
both $2\pmod5$. For $R=t/d$ we have $3\nmid R$ and $dR\equiv2\pmod5$.
This puts $R\bmod15$ in $\{8,13\}$ for $d=14$ or $\{1,11\}$ for
$d=22,77$. Each of those six rows gives a normal form on its whole
progression. The proof uses `hasMinimalTriple_of_no_decomposition` and
the period-15 identities in the existing pair cover. [38-triple theorem](SierpinskiPairSupport.lean), [pair cover](SierpinskiFactorPairCover.lean)

Thus $\gcd(t,345)>1$. Intersecting this condition with the modulo 115
restriction when $23\nmid t$ gives these 20 classes modulo 345.

```
0, 20, 23, 46, 69, 87, 92, 115, 135, 138, 161, 184, 207, 230, 250,
253, 276, 299, 322, 342
```

The class $0\pmod{345}$ includes positive indices. The index $t=0$ itself
gives $p=1$ and fails the prime hypothesis.

### Direct exclusion with 16 pair rows

Start with all 24 residues $a\in[0,344]$ satisfying $23\mid a$ or
$a\bmod115\in\{20,87,112\}$. By `hasMinimalTriple_of_no_decomposition`,
at least one of the 38 minimal triple products $z$ divides $t$. If
$t\equiv a\pmod{345}$ and $z\mid t$, then $\gcd(z,345)\mid a$ and
$\gcd(345,a)=\gcd(345,t)$. Thus $L=\operatorname{lcm}(z,\gcd(345,a))$
divides $t$. Forming $(a,L)$ for every compatible $a$ and $z$ gives
295 distinct cells.

The 16 rows below come from the base pair tables. Each row $(d,m,j)$
gives a decomposition when $d\mid t$ and $t/d\equiv j\pmod m$.
[Base pair tables](sierpinski_factor_pair_candidates.json)

| $d$ | $m$ | $j$ |
| --- | --- | --- |
| 6 | 5 | 1, 4 |
| 14 | 5 | 1, 4 |
| 14 | 15 | 8, 13 |
| 21 | 5 | 1, 4 |
| 33 | 5 | 2, 3 |
| 209 | 15 | 8, 13 |
| 437 | 5 | 2, 3 |
| 437 | 15 | 1, 11 |

For every row, $m\mid345$ and $\gcd(d,m)=1$. If $d\mid L$ and
$a\equiv dj\pmod m$, then every $t$ represented by the cell satisfies
$d\mid t$ and $t\equiv dj\pmod m$. Cancelling $d$ modulo $m$ applies
the row to the whole cell. The cells left after these exclusions project
onto exactly 12 classes modulo 345. Every counterexample index must lie
in one of them.

```
0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342
```

### Reproducing the restriction

```sh
python3 -B research/sierpinski_check_global345.py
python3 -B research/sierpinski_check_global345.py --json
python3 -B tests/test_sierpinski_global345.py
```

The checker emits `SierpinskiSemiprimeIndexCover.Row`
fields with coefficients in ascending powers of $k$ for
$p=1+278460(a+\text{period}\cdot k)$, where `residue` is $a$ and $k\ge0$.
It interpolates the `MOD23` and `LIFT115` parameters at $k=0,1,2$.
It reads the pair rows from the base table, writing $t=d(j+mk)$ with
exported residue $dj$ and period $dm$. For each row, `checked_row`
checks positivity at $k=0$, all coefficient signs, and the normal-form
identities coefficient by coefficient. The JSON gives the 20-class gcd
projection as `admissible_mod345` and the 12-class direct projection as
`surviving_mod345`. [Checker](sierpinski_check_global345.py)
