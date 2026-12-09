# Cyclotomic head family: a variable-gap identity

The identity below splits every value in an explicit polynomial sequence, and a 137-digit original H2 prime belongs to this sequence outside the 927 historical rows.

## Family

For an integer $u$ put
$$p=10u^6+10u^3+1,\qquad k=5u+4,\qquad B=2u^3(u^2-u+1)+1=2u^5-2u^4+2u^3+1 .$$
Then
$$p+k=10u^6+10u^3+5u+5=5M,\qquad M=2u^6+2u^3+u+1=(u+1)B .$$
Expanding $(u+1)(2u^5-2u^4+2u^3+1)$ gives $2u^6+2u^3+u+1$. Since $p\equiv1$ and
$k\equiv4\pmod 5$, $M\in\mathbb Z$ for every integer $u$.

## The identity

**Lemma (integer quotient).** Put $t=5u$. In $\mathbb Z[u]$,
$$3125B+4683=(5u+4)\,h(u),$$
$$h(u)=1250u^4-2250u^3+3050u^2-2440u+1952=2\,(t^4-9t^3+61t^2-244t+976).$$

*Proof.* $3125B=2t^5-10t^4+50t^3+3125$, so $3125B+4683=2(t^5-5t^4+25t^3+3904)$.
Expanding $(t+4)(t^4-9t^3+61t^2-244t+976)$ gives
$t^5-5t^4+25t^3+3904$. (Equivalently, $B(-4/5)=-4683/3125$, so $5u+4$ divides
$3125B+4683$ over $\mathbb Q$. Because $5u+4$ is primitive, Gauss's lemma puts
the quotient in $\mathbb Z[u]$.) Spot checks: $h(0)=1952=7808/4$,
$h(1)=1562=14058/9$, and $h(-1)=10942=(-10942)/(-1)$. $\square$

So $h(u)\in\mathbb Z$ for **every** integer $u$. Also $h(u)>0$ for every real $u$, because
$t^4-9t^3+61t^2-244t+976=t^2(t-\tfrac92)^2+\big(\tfrac{163}4t^2-244t+976\big)$
and the second bracket has a negative discriminant.

**Theorem.** Let $D=4683\cdot3125=14\,634\,375$ (where $4683=3\cdot7\cdot223$). Take $u=Dv-1$ with $v\ge1$, and put
$$r=4683,\quad s=3125B,\quad w=v,\quad h=h(u).$$
Then $wrs=M$ and $r+s=kh$. With
$$x=M,\qquad y=p\,w\,r\,h,\qquad z=p\,w\,s\,h$$
all positive integers, we get $\dfrac5p=\dfrac1x+\dfrac1y+\dfrac1z$.

*Proof.* $wrs=v\cdot4683\cdot3125\cdot B=DvB=(u+1)B=M$. The lemma gives
$r+s=kh$. Then
$$\frac1y+\frac1z=\frac{r+s}{pwrsh}=\frac{kh}{pMh}=\frac{k}{pM},\qquad
\frac1M+\frac{k}{pM}=\frac{p+k}{pM}=\frac{5M}{pM}=\frac5p .$$
For $v\ge1$ we have $u\ge D-1>0$, so $B,k,M,h,r,s,w>0$. $\square$

This is a polynomial identity in $v$. It holds whether $p$ is prime or composite.
The gap $k=5u+4$ is unbounded along the progression. The denominators are also
distinct: $x=M<p<y$, and $s=3125B>4683=r$ gives $y<z$.

**Remark (the shape forces $D$).** Suppose $r$ is a positive constant and $s=3125B$.
Then $r\equiv-3125B\equiv4683\pmod{5u+4}$ must hold for infinitely many $u$, so $r=4683$.
Next, $w=(u+1)/(3125\cdot4683)$ must be an integer, so $D\mid u+1$. This rules out a
smaller modulus for this shape only. It says nothing about other shapes.

## The two tests on the family

Put $V=u^3$.

1. **Head test, $(p+4)/5=2V^2+2V+1=V^2+(V+1)^2$.** Since $\gcd(V,V+1)=1$, this is
   a primitive sum of two squares, and it is odd. So every prime factor is
   $\equiv1\pmod4$. Residue requirement: none (all integers $u$).
2. **Offset-9 test, $(p+9)/10=V^2+V+1=\Phi_9(u)$.** If $u\not\equiv1\pmod3$, every
   prime factor of $\Phi_9(u)$ is $\equiv1\pmod9$, because a prime factor of $\Phi_n(u)$ that does
   not divide $n$ is $\equiv1\pmod n$. Residue requirement: $u\not\equiv1\pmod3$.
   Indeed a prime divisor $q$ cannot divide $u$ or 3. Since $(u^3-1)\Phi_9(u)=u^9-1$, the order of $u$ modulo $q$ divides 9. Order dividing 3 would give $\Phi_9(u)\equiv3\pmod q$. The order is therefore 9. Every divisor of this quotient is 1 modulo 9, which is exactly the project's neutrality predicate.

## Exact residue requirements

- Identity: $u\equiv-1\pmod{14\,634\,375}$, i.e. $u=Dv-1$, $v\ge1$.
- Offset-9 prime-factor condition: $u\not\equiv1\pmod3$. This holds automatically on the
  progression, because $3\mid D$ gives $u\equiv-1\pmod3$.
- On the progression $p-1=10u^3(u+1)(u^2-u+1)$, so $10(u+1)\mid p-1$. In particular
  $D\mid p-1$, and with $u\equiv-1\pmod3$ also $9\mid p-1$ (both $u+1$ and $u^2-u+1$
  are divisible by 3). If additionally $u\equiv-1\pmod{13\cdot17}$, then $13\cdot17\mid p-1$. That
  condition is compatible with $D$ by CRT because $\gcd(D,221)=1$.

## A certified original H2 prime

Take $u=31814269920298265399999$, obtained by multiplying $\operatorname{lcm}(D,278460\cdot1863037453200)$ by 11 and subtracting one. The value $p=10u^6+10u^3+1$ is a 137-digit prime. The index $(p-1)/278460$ is divisible by 1863037453200, which places it outside all 927 historical rows. The prime 2749 is a proper divisor of the head. The primitive sum of squares and the cyclotomic calculation establish the two neutralities above. At this input the variable gap is $159071349601491326999999$. The checker verifies primality by ten recursive Lucas certificates, checks the row conditions, and recomputes the three denominators and their exact rational sum. [Prime and decomposition checker](sierpinski_check_cyclotomic_family.py), [zero-class row argument](SierpinskiZeroIndexScreen.md).

Lean 4.33.1 verified the explicit positive denominators, their cleared equation and the consequence for the official rational decomposition predicate with trust level zero. The two axiom reports contain only propext, Classical.choice and Quot.sound. [Formal family theorem](SierpinskiCyclotomicFamily.lean).

## An arithmetic progression of original H2 primes

Fix the certified parameter above and denote its prime by $P$. Keep $r,s,k,h$ fixed. More generally, for any parameter in the identity and integer $j\ge0$, replacing $p$ by $p+5rsj$ and $w$ by $w+j$ preserves $5(w+j)rs=(p+5rsj)+k$ and $r+s=kh$. The same denominator formulas therefore give an exact decomposition at every step.

For the certified seed set $m=\operatorname{lcm}(5rs,278460\cdot1863037453200)$. Every integer $p'\ge P$ congruent to $P$ modulo $m$ gets this split and stays in the zero-index class outside all 927 rows. The modulus is coprime to $P$ as checked in the certificate. The established lower bound for a reduced progression through an original H2 prime now gives $\gg_{P,m} X/(\log X)^{3/2}$ original H2 primes up to $X$ in this progression. This proves infinitude for the arithmetic progression obtained from the seed. Primality of infinitely many values of the sextic itself is a separate issue. [Lower bound through an H2 seed](SierpinskiFixedScaleDensity.md#lower-bound-in-a-progression-through-an-h2-seed).
