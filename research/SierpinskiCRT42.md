# Structural coverage on the 42 progressions

Write $p=1+11695320n$ for $n>0$. The [42-progression
audit](SierpinskiResidual42.md) leaves four classes
$n\equiv7746,18604,22376,23421\pmod{24035}$ after the projected row and
small-prime tests described there.

For positive $r,h,d$ with $5rh\mid d+1$ and $d\mid hp+r$, set
$w=(d+1)/(5rh)$ and $s=(hp+r)/d$. From $(d+1)s=hp+r+s$,
$h\mid r+s$. Then $k=(r+s)/h$ is positive and $5wrs=p+k$.
Consequently

$$
\frac1{wrs}+\frac1{pwhr}+\frac1{pwhs}
=\frac{ph+r+s}{pwh rs}=\frac5p .
$$

This is the Type II divisor test from [DivisorSwap](SierpinskiDivisorSwap.lean).
The construction applies to arbitrary positive $p$ meeting the
divisibility conditions. In particular it needs no factorization of
$n$, the head $(p+4)/5$, or any of the twelve neutral quotients.

Take $(d,r,h,w)=(299,10,3,2)$. Since $13\mid p-1$, we get
$13\mid3p+10$. Since $11695320\equiv19\pmod{23}$, we have
$3p+10\equiv13+11n\pmod{23}$, which vanishes at $n\equiv20\pmod{23}$.
Thus **299 covers the whole classes $18604$ and $22376$**.

To exhaust one fixed $d$, enumerate $rh\mid(d+1)/5$ and solve
$11695320h n\equiv-r-h\pmod d$. For $d=299$ the possible residues of
$n$ modulo 23 are $5,6,14,20$. The remaining classes $7746,23421$
have residues $18,7$ modulo 23. For $d=399$ the possible residues of
$n$ modulo 19 are $10,12,15$. The four projected classes have residues
$13,3,13,13$ modulo 19. Thus the Type II test with this fixed $399$
has no instance in the four classes.

Run the exact arithmetic verifier from the repository root.

```sh
python3 -B research/sierpinski_check_crt42.py
```
