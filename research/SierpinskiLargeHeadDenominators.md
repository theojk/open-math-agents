# When a large prime in the head can divide a denominator

Let $p>5$ and $Q$ be primes with $p=5aQ-4$, and assume every divisor of $aQ$ is $1\bmod4$. In particular $a,Q$ are odd, $Q\equiv1\bmod4$, and $p\equiv1\bmod5$. Suppose $Q>200a^2$.

**Criterion.** A three-term decomposition of $5/p$ with at least one denominator divisible by $Q$ exists exactly when there are positive $w,u,v$ with $wuv=a$ and
$$
5wu^2+4\mid v(2u+vQ).
$$
Equivalently, test the positive divisors $b$ of $a^2$ for $5b+4\mid a(5aQ-8)$. Each successful triple gives first denominator $A+wu^2$, with $A=aQ$. Both remaining denominators are multiples of $Q$. The Lean theorem `carries_iff` proves both directions for the original denominators in any order. [Classification](SierpinskiLargeHeadDenominators.lean).

## Constructing the denominators

For such a triple put $F=5wu^2+4$, $r=(u+vQ)/2$, $k=(5wr^2+1)/F$, $h=2u$ and $s=kh-r$. The factors of $a$ are all odd and $Q>F$. The identity
$$
4(5wr^2+1)=F+5wvQ(2u+vQ)
$$
makes $k$ an integer. We have $5whr=p+F$ and $Fs=pr+h>0$. The Type I equations $r+s=kh$ and $5wrs=pk+1$ follow. They give the denominators $whr$, $whs$, $pwrs$. Since $pr+h\equiv-4r+2u=-2vQ\bmod Q$, the last two contain $Q$, and $whr=A+wu^2$. [Lean construction](SierpinskiHeadPrimeSplit.lean).

## Necessity

Use the standard Type I and Type II parametrizations, interchanging the ratio parameters so that $r\le s$. When $Q>40a^2$, the smallest denominator of any decomposition is coprime to $Q$. In Type II all three denominators are coprime to $Q$. Thus only Type I remains, with $r+s=kh$, $5wrs=pk+1$ and positive integer parameters. Here $M=whr$ is the smallest denominator since $s\ge r$, $h\le r+s\le2s$, and $p>5$. Consequently $Q\nmid whr$ and $M\le3p/5<3aQ$. Divisibility of any denominator by $Q$ forces $Q\mid s$. [Normal forms, §2](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf) and [Lean exclusions](SierpinskiTypeIILargePrime.lean).

Modulo $Q$ the equations now give $4k\equiv1$ and $h\equiv4r$. Put $f=5whr-p$. Then $fk=5wr^2+1$, so $f>0$. If $h=4r$, the positive divisor $4k-1$ of $(4k-1)f=p+4=5aQ$ would be $3\bmod4$. This contradicts the head assumption. If $h\ge Q$, the bound on $M$ gives $wr<3a$, so $k\le5wr^2+1\le45a^2+1$. This contradicts $Q\mid4k-1$ and $Q>200a^2$. It follows that $4r=h+jQ$ with $j\ge1$. In particular $whj<12a$, and each of $wh,wj,h,j$ is at most $12a$.

Put $T=whj$, $B=5(T-4a)$, $C=5wh^2+16$, and $D=4f=BQ+C$. Since $k\equiv4\bmod5$ and $Q\mid4k-1$, there is a positive integer $L$ with $4k-1=5QL$. Subtracting $f=5whr-p$ from $4fk=4(5wr^2+1)$ gives $f(4k-1)=5Q(wrj+a)$. Therefore
$$
LD=wj^2Q+T+4a,\qquad D(wj^2-LB)=80a^2+16wj^2.
$$
For the second identity, subtract $B(LD)$ from $(BQ+C)wj^2$ and use $T=whj$.

If $B<0$, we have $wh\le T<4a$, giving $C\le80a^2+16<5Q$ while $B\le-5$, contrary to $D>0$. If $B>0$, write $e=T-4a$ so $1\le e\le8a$. The positive multiple of $D$ in the preceding display gives
$$
5Q < \frac{80a^2+16(4a+e)^2}{e}
     \le 336a^2+256a <1000a^2.
$$
This contradicts $Q>200a^2$, proving $whj=4a$. The Lean theorems `whj_eq_four_a_of_large_Q` and `whj_eq_four_a_of_large_Q_nat` verify this bound over the integers and natural numbers. [Lean proof](SierpinskiTypeIResultant.lean).

The relation $4r=h+jQ$ makes $h$ and $j$ of the same parity. If both are odd, each divides $a$, so $h+jQ\equiv2\bmod4$. Hence they are both even. Writing $h=2u$, $j=2v$ gives $wuv=a$, $2r=u+vQ$, and $f=F=5wu^2+4$. The identity in the construction shows $F\mid5wvQ(2u+vQ)$. Since $\gcd(F,5wQ)=1$, this is exactly the stated test. The Lean theorem `shift_dvd_square` proves that the shift of the smallest Type I denominator is positive and divides $a^2$. [Lean proof](SierpinskiTypeINecessity.lean).

To express the result as a divisor test, put $b=wu^2$ and $c=wv^2$, so $bc=a^2$ and $F=5b+4$. Conversely, for $b\mid a^2$ take $g=\gcd(a,b)$, $u=b/g$, $v=a/g$, and $w=g/u$. Indeed $u\mid g$ follows from $u\mid gv^2$ and $\gcd(u,v)=1$. Since $5b$ and $w$ are units modulo $F$, the equivalence follows from
$
5b\,w v(2u+vQ)=5b(2a+cQ)\equiv a(5aQ-8)\pmod F.
$
For fixed $b$ the triple is unique up to permutation. From the Type I denominators we have $Z/Y=pr/h=pM/(4b)$. Substitution gives $FY=pM+4b$, hence
$
M=aQ+b,\qquad Y=\frac{pM+4b}{F},\qquad Z=\frac{pMY}{4b}.
$

The Lean theorem `denominator_identities` verifies the two integer equations that determine $Y$ and $Z$. [Uniqueness at a fixed shift](SierpinskiTypeIUniqueness.lean).

## The head $A=5Q$

On the cofactor-five progression $Q\equiv133661\bmod835380$ we have $Q\equiv2\bmod9$. The three factorizations $wuv=5$ reduce the criterion to two classes,
$$
Q\equiv-2\bmod29 \quad\text{or}\quad Q\equiv-10\bmod129.
$$
The third factorization requires $2+5Q\equiv0\bmod9$, which fails. For example, $Q=1178854841$ and $p=29471371021$ are prime and the first class applies. The smallest denominator is $5894274210$. [Prime certificates and the three denominators](SierpinskiHeadPrimeSplit.lean).

Write $p=3341521+20884500n$ and $Q=133661+835380n$. In the fifteen remaining classes of $n\bmod1247$, every possible decomposition has all three denominators coprime to $Q$. Each class has explicit solutions whenever $n\equiv1\pmod5$, $n\equiv78\pmod{125}$, $n\equiv7492\pmod{15125}$, $n\equiv7199\pmod{11875}$ or $n\equiv80\pmod{95}$. These five conditions are mutually exclusive because their residues modulo 5 are distinct. [Exclusion of multiples of $Q$](SierpinskiLargeHeadDenominators.lean) and [positive constructions](SierpinskiCofactorFiveProgressions.lean).

The theorem `restrictions` further requires $n\bmod19\in\{12,17\}$ and $n\bmod23\in\{1,9,21\}$ for a counterexample. Combining just the tests at $19,23,29,43$ gives at most $15\cdot2\cdot3=90$ classes modulo $544939$. For each of the four primes $\ell$, two distinct residues of $n\bmod\ell$ force $\ell$ to divide $p$ or $Q$. By the Chinese remainder theorem, $(19-2)(23-2)(29-2)(43-2)=395199$ classes pass those local primality checks. The count concerns indices in this progression. Whether a class contains infinitely many prime pairs is a separate question.

Testing the four moduli together gives eleven further polynomial identities. They cover 52 of the 90 classes. For prime $p$ and $Q$, the progression therefore reduces to triples with all three denominators coprime to $Q$ in the 38 classes listed in `exceptions38`. The lift $n\equiv1761\pmod{2123}$ also has an explicit solution within each class. [The eleven identities](SierpinskiCrossModulus.lean) and [the equivalence for the original conjecture](SierpinskiCofactorFiveResidual.lean).

## A divisor of the predecessor

Write $N=4+25n$, so $p-1=835380N$. Choose positive integers $m,k$ with $5km=p+m-1$. If $u+v=m-1$ and both $u,v$ divide $M=km$, the three denominators are $M,pM/u,pM/v$. Indeed, multiplying their reciprocal sum by $pM$ gives $p+u+v=5M$. For prime $p$ and $m\le p$, the two divisors are coprime and $m\le(k+1)(k+2)$. The prime $p=571$ attains equality. [Construction and bound](SierpinskiPredecessorSplit.lean).

At $n=6734268679267$, both $p=140641834232155003021$ and $Q=5625673369286200121$ are prime. This index is $252446$ modulo $544939$ and passes all twelve earlier quotient tests. The factor $53$ of $N$ contributes to $t=32436$. Taking $m=5t$, $u=27045$ and $v=135134$ gives $M=28128366846431033040$ and the three denominators above. Lean verifies the prime certificates, the residues of every divisor in each of the twelve quotients, and the resulting decomposition. [Prime certificates and explicit witness](SierpinskiResidualPrimePairExample.lean).

## A condition on the neighbor $N=4+25n$

For prime $p=3341521+20884500n$, the conjectured decomposition exists whenever $N$ is prime or $\gcd(N,2622)=1$, where $2622=2\cdot3\cdot19\cdot23$. This result uses only the primality of $p$ in the coprime case. Of the 38 classes, only $44192$ and $525766$ can have $N$ coprime to $19\cdot23$. If $N$ is also coprime to 6, subdividing each of these two classes modulo 6 leaves four progressions. Two identities cover all four. The first uses $n\equiv93\pmod{114}$ and the second $n\equiv55\pmod{1311}$. The exceptional primes $N\le23$ cannot occur at any index in the list of 38. [The two identities and the four-prime criterion](SierpinskiPrimeNeighborCover.lean).

The class $n\equiv239773\pmod{544939}$ persists in the fixed-ratio search. Here $544939$ divides $N$. More generally, for a finite collection of fixed reduced ratios, impose $p\equiv1$ at their 5-free moduli and $p\equiv21$ at a sufficiently large power of 5. A pair of ratios can be written as $eR,S$ with $e$ the full power of 5 and $RS$ coprime to 5. Neither fixed-ratio divisibility in the prime normal form holds under these congruences. This obstruction concerns the fixed formulas. The four-prime criterion and the predecessor construction use different information about the input. [Fixed-ratio obstruction](SierpinskiFixedRatioObstruction.lean) and [bounds for varying ratios](SierpinskiAffineProfileBound.lean).

## The index in the full progression

Let $p=1+278460t$ be prime. If $t$ is prime or $\gcd(t,43890)=1$, then $5/p$ is a sum of three positive unit fractions. To prove the coprime case, sort the indices by their remainders modulo $30$. Four formulas give decompositions for every admissible remainder except $13$ and $23$. Refining those two classes modulo $210$ leaves $13$ and $83$. Modulo $2310$ only $503$ survives. The last seventeen formulas cover every lift of $503$ modulo $19$ compatible with the hypotheses. The proof also provides witnesses for the six primes dividing $43890=2\cdot3\cdot5\cdot7\cdot11\cdot19$. [Residue tables and witnesses](SierpinskiPrimeIndexCover.lean).

It follows that the original conjecture is equivalent to finding a decomposition for every remaining prime $p=1+278460t$ that passes the twelve quotient tests and has composite $t$ sharing a factor with $43890$. For H2 the same reduction retains the hypotheses on $(p+4)/5$. [Formal equivalences for the original conjecture and H2](SierpinskiCompositeIndexReduction.lean).
