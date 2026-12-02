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

## Cofactor-five intersection

Write $p=1+278460t$. In the branch $p\equiv6\pmod{23}$, the joint sieve
gives $t\equiv1007\pmod{2185}$ and the modulo 345 restriction gives $3\mid t$.
Thus $t=3192+6555n$ and $t\equiv2\pmod5$, so $25\mid p+4$.
The Lean condition `Residual15` forces $t\equiv12\pmod{75}$, hence
$n\equiv4\pmod5$ and $t=29412+32775k$. The index in the Lean tables is
$m=(t-12)/75=392+437k$.
[Residual15](SierpinskiCofactorFive29Reduction.lean)

The 15 exceptional values of $m\bmod1247$ remove $p\equiv15\pmod{29}$.
All 15 have joint completions in this branch. The five exclusions in
`Remaining` preserve the projections because each base CRT class admits a
lift with $m\equiv3\pmod{125}$, which avoids all five exclusions. The local
restrictions $m\bmod19\in\{12,17\}$ and $m\bmod23\in\{1,9,21\}$ are already
satisfied here. The cross-modulus theorem `restrictions38` then leaves
exactly six classes of $k$ modulo 1247 and removes $p\equiv18\pmod{29}$.
[Remaining and local restrictions](SierpinskiCofactorFiveProgressions.lean)
[Cross-modulus restrictions](SierpinskiCrossModulus.lean)

| $k\bmod1247$ | $m\bmod544939$ | $p\bmod29$ | Exact supports | Example $t$ |
| --- | --- | --- | --- | --- |
| 5 | 2577 | 5 | 8 | 6627507440862 |
| 179 | 78615 | 5 | 8 | 2798281284612 |
| 602 | 263466 | 1 | 12 | 3728751243987 |
| 817 | 357421 | 5 | 8 | 26259806184612 |
| 1037 | 453561 | 1 | 12 | 156628362 |
| 1211 | 529599 | 1 | 12 | 947661393987 |

The 48 original exact supports in this branch become **40**. The eight
removed supports are $\{3,11,19\}\cup E$ for $E\subseteq\{7,37,43\}$.
Equivalently, the new inclusion minima are $\{2,3,19\}$ and
$\{3,11,19,29\}$, and every extension within $U\setminus\{5,23\}$ occurs.
In particular, odd $t$ in this branch must be divisible by $11\cdot29$.
There are 88 original pairs of an exact support and $t\bmod63365$, 64 after
`Residual15` and `Remaining`, and 40 after `restrictions38`. The final 40
pairs give 60 triples when $m\bmod544939$ is included. On the common period
$L=6404191245375000$, the successive full residue counts for `Residual15`,
`Remaining` and `restrictions38` are 84,012,500, 66,537,900 and 25,417,260.

For odd $t$ in this branch, $11\mid t$ and $t=29412+32775k$ give
$k\equiv15\pmod{22}$. The additional condition $29\mid t$ leaves
$k\bmod1247\in\{602,1037,1211\}$. Together these conditions leave
$t\bmod899149350\in\{606203037,857128437,878038887\}$. Each of the three
classes has a representative in the joint sieve.

### Three global rows for the odd branch

The three rows below give decompositions for $p=1+278460t$ on the listed
index classes. The verifier checks the normal-form identities coefficient
by coefficient in the nonnegative integer parameter $s$.

| Type | Progression for $p$ | Sufficient index class |
| --- | --- | --- |
| I | $7381+15480s$ | $t\equiv45\pmod{86}$ |
| I | $581+1840s$ | $t\equiv87\pmod{92}$ |
| II | $1901+6080s$ | $t\equiv133\pmod{304}$ |

In the first row take $r=35+72s$, $k=1829+7525s+7740s^2$, $v=k-r$,
$h=1$ and $w=43$. Then $r+v=kh$, $215r=p+144$ and $144k=215r^2+1$.
Consequently $5wrv=215r(k-r)=pk+1$, the Type I identity. All five
parameters are positive for $s\ge0$.

The common period of the three exclusions and $899149350$ is
$7193194800=8\cdot899149350$. The three old classes thus give $3\cdot8=24$
lifts. The first row covers all eight lifts of $606203037$. For the bases
$857128437$ and $878038887$, the surviving lift offsets are respectively
$2,4,6$ and $1,3,7$, in units of $899149350$. A counterexample in this odd
branch must therefore have one of these six residues modulo $7193194800$.

```
1777188237, 2655427137, 3575486937, 4453725837, 6252024537, 7172084337
```

These six are the classes left by the three rows applied to the cofactor-five
projection above. The earlier gap-19 criteria already cover lifts with
$t\equiv5,7\pmod{16}$. In particular the Type II row only hits lifts with
$t\equiv5\pmod{16}$, and the Type I row of period 92 also covers the
$t\equiv7\pmod{16}$ lifts. The six residues are necessary conditions and
leave the other earlier tests to be applied. [Earlier gap-19 criteria](SierpinskiReciprocal19.md#joint-restrictions-and-witnesses)

### Five further identities on the odd branch

The five identities give a normal form whenever any one of the following
conditions holds for the index in $p=1+278460t$.

| Index modulus | Sufficient residues |
| --- | --- |
| 7 | 3, 4, 5 |
| 14 | 1 |
| 805 | 317 |

In the odd branch under consideration, every one of the six possible indices
above satisfies $t\equiv87\pmod{115}$. The common period of 115, 2 and
the five identities is 1610. Among the odd residues congruent to 87 modulo
115, only 777 and 1007 survive the five identities. Their residues modulo
7 are 0 and 6. The modulus 7193194800 is coprime to 7, so the six classes
leave twelve possible classes modulo $50352363600$. The original three
classes had 168 lifts to this same modulus. For example, the possible indices
$t=857128437+899149350j$ have $j\bmod56\in\{2,10,30,38,44,52\}$.
[Five Lean certificates](SierpinskiOddSeven.lean) and [theorem for the original decomposition](SierpinskiOddBranchReduction.lean).

For the whole reduced progression, the twelve original classes modulo 345
give 168 classes modulo 4830. Applying just these five identities to those
classes leaves 82 modulo 4830. This separate count does not assume an odd
index or a value of $p\bmod23$. [Exact finite checks](sierpinski_check_cofactor_support.py).

### The 12 classes modulo 345

The cofactor-five results apply when $t\equiv2\pmod5$, which occurs in
classes 87, 207 and 342. The local restrictions remove the entire
$t\equiv1357\pmod{2185}$ class inside 207. All **12 classes modulo 345**
survive. The union of their exact supports has size 689 through
`Remaining`, 681 after the local restrictions, and **645** after
`restrictions38`. Among these 645 supports, 26 are inclusion-minimal: 25 triples and the quartet $\{3,11,19,29\}$. Of the former 29 minima, $\{2,3,23\}$, $\{3,19,29\}$, $\{3,11,19\}$ and $\{3,11,29\}$ cease to occur as exact supports.

| $t\bmod345$ | Joint supports | After `Remaining` | After local restrictions | After `restrictions38` | Example $t$ |
| --- | --- | --- | --- | --- | --- |
| 0 | 112 | 112 | 112 | 112 | 0 |
| 20 | 48 | 48 | 48 | 48 | 58190825 |
| 23 | 79 | 79 | 79 | 79 | 467235593 |
| 87 | 48 | 48 | 48 | 40 | 156628362 |
| 115 | 112 | 112 | 112 | 112 | 305917480 |
| 135 | 88 | 88 | 88 | 88 | 913552200 |
| 138 | 80 | 80 | 80 | 80 | 660184203 |
| 207 | 120 | 120 | 112 | 112 | 7987715862 |
| 230 | 96 | 96 | 96 | 96 | 160613600 |
| 250 | 84 | 84 | 84 | 84 | 422014600 |
| 253 | 32 | 32 | 32 | 32 | 796923688 |
| 342 | 86 | 86 | 86 | 34 | 118890628362 |

The verifier uses the joint checker to fix $a=t\bmod63365$ and tests both
possible nonzero coordinates modulo 3 when $3\nmid t$. In the cofactor-five
classes, each admissible $a$ and each $m\bmod1247$ fix a unique class of $t$
modulo $75\cdot544939$. The verifier scans its translates modulo
$5\cdot186303745320$, checks the applicable pair rows, and counts the lifts
modulo $L$ using the disjoint exclusions of `Remaining`. Each example
represents a full class modulo $L$ with $\gcd(1+278460t,278460L)=1$.
Dirichlet's theorem supplies prime values in each class, including positive
indices in the class represented by 0. These witnesses establish exactness
for the listed sieve conditions. [Verifier](sierpinski_check_cofactor_support.py)

```sh
python3 -B research/sierpinski_check_cofactor_support.py
python3 -B research/sierpinski_check_cofactor_support.py --witnesses
```
