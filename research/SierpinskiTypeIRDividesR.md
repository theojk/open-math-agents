# Type I with R | r: exact conditions and a bound on R

Status: hand proof and one hand-checked numerical example. Not formalized in Lean,
not machine-checked. No earlier research file was used.

## Hypotheses and notation

Let M = 278460 = 2^2 * 3^2 * 5 * 7 * 13 * 17.

- p = 1 + B*R, where R is prime and M | B (in particular 5 | B).
- (r, s, k, w) are positive integers with k | r + s and 5*r*s*w = p*k + 1 (Type I).
- R | r. Write r = b*R with b a positive integer.

Primality of R and p is never used below.

## 1. R divides k + 1

Since p ≡ 1 (mod R), we get p*k + 1 ≡ k + 1 (mod R). Also R | r, so R | 5*r*s*w = p*k + 1.
Hence R | k + 1. Write k + 1 = a*R with a a positive integer (k >= 1 gives a >= 1).
So k = a*R - 1, and gcd(a, k) = 1 because a*R ≡ 1 (mod k).

## 2. Reduction

Compute p*k + 1 = (1 + B*R)(a*R - 1) + 1 = R*(a + B*k). Dividing
5*b*R*s*w = R*(a + B*k) by R gives

  (E)  5*b*w*s = a + B*k.

So the hypotheses are equivalent to: k = a*R - 1, (E), and k | r + s.

Caution: for a given integer s satisfying (E), the divisibility k | r + s does not
follow. It is an extra condition on s, hence on B (see Section 3).

## 3. Necessary and sufficient conditions for fixed a, b, w, R and varying B

Fix a, b, w, R with k = a*R - 1 >= 1. Put

  g = gcd(M, 5*b*w),   c = (a + 5*b^2*w*R)/k   (when k divides the numerator).

**Claim.** There exist positive integers B, s with M | B, (E) and k | r + s if and only if

- (T1) a + 5*b^2*w*R ≡ 0 (mod k), and
- (T2) c ≡ 0 (mod g), i.e. a + 5*b^2*w*R ≡ 0 (mod k*g).

(T2 implies T1; they are listed separately to show where each comes from.)
When they hold, the admissible B are exactly the positive solutions of

  B ≡ 0 (mod M),   B ≡ -c (mod 5*b*w),

a single residue class modulo lcm(M, 5*b*w), and then s = (a + B*k)/(5*b*w).

Proof. Substitute s. The condition k | r + s means r + s = k*t, so s = k*t - b*R with t an
integer. Putting this in (E):

  5*b*w*(k*t - b*R) = a + B*k,  so  B*k = 5*b*w*k*t - (5*b^2*w*R + a).

(Necessity of T1.) k divides the left side and 5*b*w*k*t, so k | a + 5*b^2*w*R.
Then B = 5*b*w*t - c with c an integer.
(Necessity of T2.) B ≡ 0 (mod M) and B ≡ -c (mod 5*b*w) are compatible only if
gcd(M, 5*b*w) = g divides c, by the Chinese remainder theorem.
(Sufficiency.) Assume T1, T2. Choose B > 0 in the CRT class above. Then
t := (B + c)/(5*b*w) is an integer, and s := k*t - b*R satisfies (E) by the computation
above reversed. Since B > 0, (E) gives s = (a + B*k)/(5*b*w) > 0. Finally
r + s = k*t, so k | r + s. QED

Remarks.

- T1 is equivalent to k | a^2 + 5*b^2*w: multiply by a, which is invertible mod k, and use
  a*R ≡ 1 (mod k). This form is necessary only. It does not involve B or M, so it does
  not by itself give existence of B, s. T2 is the part that sees B, through M.
- 5 | g, so T2 gives 5 | c, and then c*k = a + 5*b^2*w*R forces 5 | a. This is the same as
  reducing (E) modulo 5 with 5 | B. Write a = 5*a'. Then k ≡ -1 (mod 5), so gcd(k, 5) = 1
  and T1 sharpens to k | 5*a'^2 + b^2*w.

## 4. Bound on R for fixed a, b, w

Let a = 5*a' (forced by Section 3) and N = 5*a'^2 + b^2*w > 0. T1 gives k | N, so
k <= N, that is a*R - 1 <= N, and

  R <= (N + 1)/a = (5*a'^2 + b^2*w + 1)/(5*a').

For fixed (a, b, w) the value k = a*R - 1 is a divisor of N congruent to -1 modulo a, so at
most finitely many R occur. The bound does not involve B. This is only a statement for fixed
(a, b, w): the bound grows with b^2*w and gives no uniform bound on R otherwise.

## 5. Tested example

a = 5, b = 1, w = 19, R = 5, so k = 24, a' = 1, g = gcd(278460, 95) = 5.

- T1: a + 5*b^2*w*R = 5 + 475 = 480 = 24*20, so c = 20.
- T2: g = 5 divides c = 20.
- CRT: B ≡ 0 (mod 278460), B ≡ -20 ≡ 75 (mod 95). Writing B = 278460*m and using
  278460 ≡ 15 (mod 95): 15*m ≡ 75 (mod 95), so m ≡ 5 (mod 19). Smallest B = 1392300.
- t = (B + c)/95 = 1392320/95 = 14656, s = 24*14656 - 5 = 351739.
- Direct check: p = 1 + B*R = 6961501, p*k + 1 = 167076025, and
  5*r*s*w = 5*5*351739*19 = 167076025. ✓ Also r + s = 351744 = 24*14656. ✓

This checks the algebra by hand only. R = 5 divides B here, and the primality of p = 6961501
was not tested, so it is not a candidate counterexample.
