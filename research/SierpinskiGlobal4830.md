# Global residue covers modulo 4830

Let $t\in\mathbb N$ and $p=1+278460t$. If $p$ is prime, $p\equiv6\pmod{23}$, and $5/p$ has no decomposition into three positive unit fractions, then **$11\mid t$**, for either parity of $t$.

## Proof

The cofactor-five reduction `normalForm_or_indexResidues` gives $t=12+75m$ with $m\bmod544939$ in $\{2577,78615,263466,357421,453561,529599\}$. A normal form gives a decomposition by `decomposition_of_normalForm`. The six representatives give $57\mid t$ and $t\bmod115=87$. Both congruences hold on every lift since $75\cdot544939=40870425$ is divisible by $57$ and $115$. [Cofactor-five reduction](SierpinskiOddThree.lean), [normal form](SierpinskiPrimeNormalForm.lean)

The initial congruences give $t\equiv3192\pmod{6555}$. Reduce modulo $72105=11\cdot6555$. Each progression $(d,a)$ in the table means $t\equiv a\pmod d$, and each $d$ divides $72105$.

| $t\bmod11$ | $t\bmod72105$ | Exclusion |
| ---: | ---: | --- |
| 0 | 16302 | $11\mid t$ |
| 1 | 9747 | Earlier row $(627,342)$ |
| 2 | 3192 | Earlier row $(627,57)$ |
| 3 | 68742 | Earlier row $(627,399)$ |
| 4 | 62187 | New row $(55,37)$ |
| 5 | 55632 | New row $(253,225)$ |
| 6 | 49077 | Reciprocal gap-19 overlap $(55,17)$ |
| 7 | 42522 | New row $(4807,4066)$ |
| 8 | 35967 | Earlier row $(14421,7125)$ |
| 9 | 29412 | $11\mid p$ and $p>11$ |
| 10 | 22857 | Earlier row $(627,285)$ |

The earlier rows come from `SierpinskiOddIndexCover`. Their polynomial identities apply on the full progressions. The checker verifies the listed rows coefficient by coefficient at $t=a+dj$ for $j\ge0$. The five witness polynomials $r,s,k,h,w$ have nonnegative coefficients and positive constant terms. They satisfy $r+s=kh$ and either $5wrs=pk+1$ (Type I) or $5wrs=p+k$ (Type II). The corresponding denominators are $(pwrs,whr,whs)$ and $(wrs,pwhr,pwhs)$. The case $t\equiv9\pmod{11}$ is composite since $278460\equiv6\pmod{11}$ and $t>0$. Thus the only remaining class is $t\equiv16302\pmod{72105}$. [Earlier rows](SierpinskiOddIndexCover.lean), [Lean row interface](SierpinskiSemiprimeRow.lean)

## Refinement modulo 43 and for even indices

Under the same hypotheses, the six cofactor classes give $t\bmod43$ equal to $2,20,0,0,2,20$ in the order listed above. The step $40870425$ is a multiple of 43. If $t\equiv2\pmod{43}$, its residue modulo 86 is 2 for even $t$ and 45 for odd $t$. The new row $(86,2)$ and the earlier row $(86,45)$ give decompositions in those two cases. Thus $t\bmod43\in\{0,20\}$ for either parity. [Earlier period-86 row](SierpinskiOddThreePositive.lean)

Since $t\equiv16302\pmod{72105}$, every surviving $t$ is a multiple of $627=57\cdot11$. If $t$ is even, write $t=16302+144210j=1254(13+115j)$ with $j\in\mathbb N$. In this parametrization $t\equiv5+31j\pmod{43}$, so the two possibilities are $j\equiv4,31\pmod{43}$. Combining the congruences gives the following representatives.

| $t\bmod43$ | Either parity, $t\bmod3100515$ | Even $t$, $t\bmod6201030$ |
| ---: | ---: | ---: |
| 0 | 593142 | 593142 |
| 20 | 1386297 | 4486812 |

## Modular counts

The baseline lifts the twelve surviving classes modulo 345 to 168 classes modulo 4830. The five existing rows $(7,3)$, $(7,4)$, $(7,5)$, $(14,1)$ and $(805,317)$ leave 82. The nine new rows are $(35,30)$, $(35,23)$, $(25,8)$, $(25,18)$, $(25,23)$, $(86,2)$, $(55,37)$, $(4807,4066)$ and $(253,225)$. [Modulo 345 reduction](SierpinskiIndex345Reduction.lean), [five existing rows](SierpinskiOddSeven.lean)

The global comparison counts the union of the following earlier exclusions inside the 82-class baseline.

- All ten `OddIndexCover` rows, including the parity-independent identities. Their periods and residues are $(627,57)$, $(627,285)$, $(627,342)$, $(627,399)$, $(1254,171)$, $(1254,741)$, $(1254,1083)$, $(6270,1767)$, $(14421,7125)$ and $(9570,6237)$. [Earlier index rows](SierpinskiOddIndexCover.lean)
- The three `OddThreePositive` rows $(86,45)$, $(92,87)$ and $(304,133)$, all supported on odd $t$. [Earlier positive rows](SierpinskiOddThreePositive.lean)
- The two explicit gap-19 overlaps $(55,17)$ and $(25,13)$. The first has the reciprocal gap $k=19$. The second forces $25\mid(p+19)/20$ and is also certified by the Type I row in the checker. [Earlier gap-19 criteria](SierpinskiReciprocal19.md#joint-restrictions-and-witnesses)

At the original modulus 4830, the two rows for residues 23 and 30 modulo 35 eliminate 18 of the 82 classes, leaving **64**. At modulus 24150 the 82 classes have 410 lifts. Applying these two rows and the four rows for residues 8, 13, 18 and 23 modulo 25 leaves **260**. Each count tests all representatives in the stated modulus.

The core period for the baseline and new rows is $217036050$. The common period including the earlier rows is $50352363600=8\cdot29\cdot217036050$. Each core class coprime to the core in the sense $\gcd(p,217036050)=1$ has eight lifts in the extra power of two and 28 admissible lifts modulo 29. The only older rows requiring those extra coordinates are $(92,87)$, $(304,133)$ and $(9570,6237)$. The first two match disjoint sets of four and one of the eight lifts when their shared coordinates match. The third matches one of the 28 lifts when $t\equiv6237\pmod{330}$.

| Global count per common period | Classes |
| --- | ---: |
| Lifts of the 82-class baseline | 854,843,440 |
| Baseline with $\gcd(p,50352363600)=1$ | 694,310,400 |
| Hit by the counted earlier rules | 76,329,496 |
| Raw union hit by the nine new rows | 255,457,440 |
| Hit by both earlier and new rules | 18,242,224 |
| Increment after overlap | 237,215,216 |
| Left after both unions | 380,765,688 |

The even comparison for $p\equiv6\pmod{23}$ starts from the 82-class projection and the six cofactor classes. It imposes coprimality of $p$ with `MODULUS`, the 872 factor-pair rows where the pair divides $t$, the earlier index and gap-19 rows listed above, and the five `Remaining` exclusions from the cofactor-five reduction. The three `OddThreePositive` rows have empty intersection with even $t$. The counts are residue classes modulo $6404191245375000$. The checker scans the smaller period $931518726600$ and weights each class by the number of lifts surviving `Remaining`. [Pair covers](SierpinskiPairSupport.md), [cofactor restrictions](SierpinskiCrossModulus.lean)

| $m\bmod544939$ | Before the nine rows | After the nine rows |
| ---: | ---: | ---: |
| 2577 | 2,809,620 | 0 |
| 78615 | 2,809,620 | 1,197,900 |
| 263466 | 2,962,080 | 1,263,240 |
| 357421 | 2,809,620 | 1,197,900 |
| 453561 | 2,962,080 | 0 |
| 529599 | 2,962,080 | 1,263,240 |
| **Total** | **17,315,100** | **4,922,280** |

Run from the repository root with Python 3 and assertions enabled. The default command verifies the rows and reproduces the counts. `--json` emits the nine new rows as coefficient lists in ascending order for Lean. The counts use modular filters on $p$ and do not test primality of individual denominators. [Checker](sierpinski_check_global4830.py)

```sh
python3 research/sierpinski_check_global4830.py
```
