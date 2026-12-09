# An exact small-prime screen in the zero index class

This check starts from commit `f8d8c4c`. The target is a prime
$p=1+278460t$ in the 260 index classes, outside the 872 pair rows and
55 global rows, with the parent H2 head condition, twelve neutral
quotients, and `FurtherResidual`.
[H2](../reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.lean)
[Twelve quotients](SierpinskiTwelveQuotients.lean)
[`FurtherResidual`](SierpinskiOffset29Residual.lean)

## Earlier examples

The index and row columns below were recomputed with the existing
`residue_tables` checker. The seven previously certified twelve-neutral
examples all miss at least one of the requested index or row conditions.

| Prime | Index mod 24150 | In the 260 | Pair hits | Global hits | Neutral quotients |
| ---: | ---: | :---: | ---: | ---: | ---: |
| 235251638891369101 | 21735 | yes | 1 | 0 | 12 |
| 402349005103501 | 13225 | no | 7 | 1 | 12 |
| 140641834232155003021 | 22287 | yes | 3 | 1 | 12 |
| 11206710827577721 | 17682 | yes | 4 | 0 | 12 |
| 11757489444071281 | 5418 | no | 6 | 2 | 12 |
| 3086267846256241921 | 7602 | no | 0 | 1 | 12 |
| 238807357825161696481 | 3738 | no | 0 | 2 | 12 |
| 2160815627881 | 7728 | yes | 0 | 0 | 3 |
| 1701715964037743253601 | 1610 | yes | 0 | 0 | 5 |
| 220817162092758171538918320001 | 0 | yes | 0 | 0 | 2 certified, Q3 fails |

The examples in the second, eighth and ninth rows satisfy
`FurtherResidual`. The last row is the previous zero-class square-head
example. Its divisor $400363837\equiv7\pmod9$ is odd and divides
$(p+9)/5$, so it also divides $Q_3=(p+9)/10$.
[Earlier twelve-neutral examples](SierpinskiAdaptive42.md)
[Two row-avoiding 42 examples](SierpinskiResidual42.md)
[Gap-19 example](SierpinskiReciprocal19.md)
[Class-1610 seed](SierpinskiSquarePell1610.md)
[Zero-class square head](SierpinskiZeroSquareFactors.md)

## Finite sieve

The existing [row loader](sierpinski_check_square_pell_variable.py)
gives $L=1863037453200$ as the least common multiple of $24150$,
the 872 pair periods $dm$, and the 55 global periods. The checker
verifies that class zero is in the 260 and that every covered residue
is nonzero. Thus $t=Lj$ has the required index and misses all rows.
Also $(p+29)\bmod430=30$ and $(p+4)\bmod25=5$, so the two
congruence conditions in `FurtherResidual` hold.

The sieve takes the polynomials in $j$ for $p$, the twelve quotients in
[checker order](sierpinski_check_adaptive42.py), and $Q_{29}=(29p+1)/30$.
Every constant term is one. For each small prime $q$ it removes roots
of $p$ modulo $q$, roots of a quotient with $q$ outside that quotient's
allowed residues, and roots of $Q_{29}$ with $q$ outside `Allowed29`.
The bound on $q$ is strictly less than $p(1)$, so a divisor of $p$
in this sieve proves compositeness. At $Q_{29}$ the sieve tests
individual primes, with products of factors to be checked separately.

```sh
python3 -B research/sierpinski_zero_index_screen.py 10000000 --prime-bound 300000 > survivors.txt
sha256sum survivors.txt
```

The inclusive range $1\le j\le 10000000$ leaves 32 indices, with
SHA-256 `7144779b629a2c1d5806c30f04246733358c1cfdf8d7ba79137cdbdae5a0bb2c`.
Each excluded index has a small-prime obstruction. The 32 survivors
require additional analysis.
