# Closure of the two remaining classes for d = 437

Let $p=1+121687020R$. All positive integers $R$ in either class
$24120889$ or $77368699$ modulo $106581090$ give a decomposition of $5/p$
into three positive unit fractions. The four identities below apply to
these classes without a primality assumption on either $R$ or $p$.
Together with the [37/29 reduction](Sierpinski437Reduction.md) from
`7dc7515` and its base cover from `f037e1e`, they settle $t=437R$
for every prime $R$ and prime $p=1+278460t$.

| Row | $R$ residue | Modulus | $r$ | $f$ | Fixed parameter |
| ---: | ---: | ---: | ---: | ---: | :--- |
| 1 | 1 | 44 | 88 | 259 | $w=2$ |
| 2 | 19 | 24 | 1 | 224 | $h=27$ |
| 3 | 23 | 1624 | 22736 | 139 | $w=2$ |
| 4 | 175 | 516 | 3096 | 1598219 | $w=78$ |

In a row with fixed $w$, set $h=(p+f)/(5rw)$. In a row with fixed $h$,
set $w=(p+f)/(5rh)$. Then set

$$k=\frac{5r^2w+1}{f},\qquad s=kh-r.$$

The table makes $h,w,k$ integer affine functions of the nonnegative
progression index. Their constant terms are positive and their slopes
are nonnegative. At the least representative of each row, $kh>r$,
so $s$ is positive throughout the row.

The equations $5rhw=p+f$ and $fk=5r^2w+1$ give $5wrs=pk+1$ by
substituting $s=kh-r$. Thus each row has the Type I identity

$$\frac5p=\frac1{whr}+\frac1{whs}+\frac1{pwrs}.$$

Write $R=a+106581090j$ in either parent class. The joint modulus with
the four rows is $426324360$, so it suffices to check $j$ modulo $4$.

| $a$ | $j=0$ | $j=1$ | $j=2$ | $j=3$ |
| ---: | ---: | ---: | ---: | ---: |
| 24120889 | 1 | 2 | 1 | 3 |
| 77368699 | 4 | 1 | 4 | 1 |

Run both verifiers from the repository root.

```sh
python3 -B research/sierpinski_check_437.py
python3 -B research/sierpinski_check_437_extension.py
```

The extension verifier uses only the standard library and the four rows.
It checks their integer coefficients and positivity, clears denominators
to verify each polynomial identity exactly, and enumerates the eight
lifts of the two parent classes. The cover has no remaining classes.
