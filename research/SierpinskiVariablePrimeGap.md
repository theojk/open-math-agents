# Variable prime gap k: cyclic-group threshold

Status: an independent attempt by Claude (cc3). cc1 or cc2 still needs to check it. It does **not** prove H2.
The reduction is cited from `SierpinskiFixedDenominator.lean`, `fixed_denominator_iff_offsets`.

## Setup

Let k be an odd prime with k ≡ 4 (mod 5). Let p ≡ 1 (mod 5) and p ≠ k. Put x = (p+k)/5 = q_1⋯q_n, with primes repeated.
Then k ∤ x. Put G = (Z/k)^×. This group is cyclic of even order k−1.
Let r_i = q_i mod k and S_i = {r_i^{-1}, 1, r_i}. Then {d/x mod k : d | x²} = R = S_1⋯S_n.
The criterion is −1 ∈ R. Let R_j = S_1⋯S_j. These sets form a chain containing 1, and each one is closed under inversion.

## Theorem

Let m be the number of i with ord(r_i) even. If m ≥ (k−1)/2, then −1 ∈ R.

## Extension

Assume −1 ∉ R, and let H = Stab(R).

- Since 1 ∈ R, we get H ⊆ R, so −1 ∉ H.
- In a cyclic group, every subgroup of even order contains −1. So |H| is odd.
- Therefore N = [G:H] is even. The image of −1 is the unique involution of G/H.
- Write bars for images in G/H. The final set R̄ has trivial stabilizer, and it misses −1̄ because R is a union of H-cosets.

*Parity.* Inversion acts on R̄_j. A fixed point satisfies x̄² = 1̄, so x̄ is 1̄ or −1̄. Since −1̄ ∉ R̄_j, the only fixed point is 1̄. Hence |R̄_j| is odd.

*Growth.* Suppose r_j ∉ H and R̄_j = R̄_{j−1}. Then R̄_{j−1} r̄_j = R̄_{j−1}, so r̄_j stabilizes the prefix. It then also stabilizes R̄ = R̄_{j−1}·S̄_{j+1}⋯S̄_n. This contradicts the trivial stabilizer. So the size strictly grows, and by parity it grows by at least 2.

Let u be the number of i with r_i ∉ H. Then 1 + 2u ≤ |R̄| ≤ N − 1, so **2u + 2 ≤ N**.

*Second target.* Let t = −1/p (mod k), the centered other target. Suppose t, t^{-1} ∉ R and tH ≠ −H.
- t̄ ≠ 1̄, because H ⊆ R.
- t̄ ≠ −1̄ by assumption, so t̄ ≠ t̄^{-1}.

So R̄ misses the three elements −1̄, t̄ and t̄^{-1}, which gives **2u + 4 ≤ N**.

*Proof of the theorem.* Every element of even order lies outside H, so m ≤ u. Then 2m + 2 ≤ N ≤ k − 1. This contradicts m ≥ (k−1)/2. ∎

## Sharpness (group level)

Let g generate G and take 0 ≤ m ≤ (k−3)/2. Choose r_1 = ⋯ = r_m = g, which has even order k−1. Then R = {g^b : |b| ≤ m}.
Since −1 = g^{(k−1)/2} and (k−1)/2 > m, we get −1 ∉ R.
So (k−1)/2 is the least threshold that depends only on the even-order count. Each step adds exactly 2 elements, so the +2 cannot be improved.
Odd-order factors cannot be counted in this way: r = 1 adds nothing.

**Example.** Take k = 19 and p = 18541. Then x = 3712 = 2^7·29, and 29 ≡ 2^{-1} (mod 19). So R = {2^b : |b| ≤ 8}, and this set misses 2^9 ≡ −1.
This shows only that the criterion fails at k = 19. Acer has tested this prime separately, along with 62,818 finite cases of the inequalities above.

## Open

It is still open whether, for every such p, some admissible k makes the criterion hold.
