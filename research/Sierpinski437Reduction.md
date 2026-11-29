# The 37/29 reduction for d = 437

Let $R\ge1$ and $p=1+121687020R$, where $121687020=278460\cdot437$.
If $p$ is prime and $\gcd(R,106581090)=1$, the certificate gives a decomposition
of $5/p$ into three positive unit fractions except possibly in the following classes.

| $R\bmod106581090$ | $R\bmod99330$ | $R\bmod37$ | $R\bmod29$ | $R\bmod2880570$ |
| ---: | ---: | ---: | ---: | ---: |
| 24120889 | 83029 | 34 | 23 | 1076329 |
| 77368699 | 89959 | 34 | 5 | 2473879 |

The last column gives the two reported classes from the 29-first run. Each
admits 35 compatible lifts modulo $106581090=99330\cdot37\cdot29$, and exactly
one survives the 37/29 certificate. The table lists the exact complement of the
checked cover among compatible residues.

| Added prime $q$ | Excluded $R\bmod q$ | Compatible lifts | Remaining classes |
| ---: | :--- | ---: | :--- |
| 37 | 0, 29 | 105 | 189289, 1727749, 2069629 modulo 3675210 |
| 29 | 0, 7 | 81 | 24120889, 77368699 modulo 106581090 |

In each lift, $R\equiv0\pmod q$ is excluded by coprimality. The other excluded
residue solves $1+121687020R\equiv0\pmod q$. Since $p>q$, it is incompatible
with primality of $p$.

The reduction to these two classes also holds for every prime cofactor $R$.
The six primes dividing $99330$ have explicit decompositions in the base
certificate. The table gives proper factors of $p$ for the two added primes.

| $R$ | Factorization of $p$ |
| ---: | :--- |
| 29 | $37\cdot95376313$ |
| 37 | $59\cdot76312199$ |

Run `python3 research/sierpinski_check_437.py` from the repository root. It
reuses the integer polynomial identity checker from the base certificate and
checks each row at its least representative with rational arithmetic. It
recomputes the base classes by sieving modulo $99330$, constructs the lifts by
CRT, and checks all eight finite cofactor cases. The 67 added rows preserve the
37/29 checkpoint data. The original serialization has SHA-256
`8a757e16420783798e295ca143ab65ade6a32a88f375407f575516ce8a2a2827`.

The base data were committed in `f037e1e`. The checked decomposition criterion
is shared with the factor-pair checker. The Lean reduction to these factor
pairs is in [SierpinskiFactoredIndexReduction.lean](SierpinskiFactoredIndexReduction.lean).

The 67 Lean rows are in [Sierpinski437Certificate.lean](Sierpinski437Certificate.lean).
Regenerate them with `python3 research/sierpinski_generate_factor_pair_lean.py --lift-437`.
The theorem `Sierpinski437Reduction.decomposition_or_terminal` reuses the base
cover and the finite factorizations above.
[Lean reduction](Sierpinski437Reduction.lean).
