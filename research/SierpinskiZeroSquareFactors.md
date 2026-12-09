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

The multiplier $2$ distinguishes this witness from the multiplier
$1$ in [HeadFactorShift](SierpinskiHeadFactorShift.lean). The index
congruences and the hypotheses of the reduced H2 statement require
separate checks.
