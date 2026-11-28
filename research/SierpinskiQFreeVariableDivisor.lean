import SierpinskiDivisorSwap
import SierpinskiPrimeNormalForm

/-! Variable-divisor Type II constructions for `5/p` when `p + 4 = 25*Q`. -/

namespace SierpinskiQFreeVariableDivisor

open SierpinskiDivisorSwap (TypeII)
open SierpinskiPrimeNormalForm (Decomposition NormalForm hasSierpinskiDecomposition_iff_decomposition)
open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- The Type II parameters have weight `a`, ratios `b,c`, and sum multiplier `e`. -/
structure Witness (p a b c e : ℕ) : Prop where
  p_pos : 0 < p
  b_pos : 0 < b
  c_pos : 0 < c
  balance : 5 * a * b * c * e = p * e + b + c
  typeII : TypeII p b e c a
  normalForm : NormalForm p
  x_pos : 0 < a * b * c
  y_pos : 0 < p * a * e * b
  z_pos : 0 < p * a * e * c
  decomposition : Decomposition p (a * b * c) (p * a * e * b) (p * a * e * c)

/-- Use the displayed denominators in the official rational decomposition predicate. -/
theorem Witness.hasSierpinskiDecomposition {p a b c e : ℕ} (h : Witness p a b c e) :
    HasSierpinskiDecomposition p :=
  (hasSierpinskiDecomposition_iff_decomposition h.p_pos).mpr
    ⟨a * b * c, p * a * e * b, p * a * e * c, h.x_pos, h.y_pos, h.z_pos, h.decomposition⟩

private theorem witness_of_balance {p a b c e : ℕ} (hp : 0 < p) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hbal : 5 * a * b * c * e = p * e + b + c) : Witness p a b c e := by
  let k := 5 * a * b * c - p
  have hlt : p < 5 * a * b * c := by
    by_contra! hle
    have := Nat.mul_le_mul_right e hle
    omega
  have heq : p + k = 5 * a * b * c := by dsimp [k]; omega
  have hsum : b + c = k * e := by
    have h := congrArg (· * e) heq
    rw [Nat.add_mul, hbal] at h
    omega
  have hk : 0 < k := by dsimp [k]; omega
  refine ⟨hp, hb, hc, hbal, ⟨k, hk, hsum, heq.symm⟩,
    ⟨b, c, k, hb, hc, hk, ⟨e, hsum⟩, Or.inl ⟨a, ?_⟩⟩,
    by positivity, by positivity, by positivity, ?_⟩
  · rw [heq]
    ring
  unfold Decomposition
  calc
    _ = (p ^ 2 * a ^ 2 * b * c * e) * (5 * a * b * c * e) := by ring
    _ = (p ^ 2 * a ^ 2 * b * c * e) * (p * e + b + c) := by rw [hbal]
    _ = _ := by ring

private theorem balance_of_factors {p a b c d e u v : ℕ}
    (hcoef : 5 * a * e * b = d * u + 1) (hshift : p * e + b = d * v)
    (hc : u * c = v) : 5 * a * b * c * e = p * e + b + c := by
  calc
    _ = (5 * a * e * b) * c := by ring
    _ = d * (u * c) + c := by rw [hcoef]; ring
    _ = _ := by rw [hc, ← hshift]

/-- A common divisor of `105*a*e²+1` and `25*e*(Q-1)` with quotients
`m,t` gives the minus construction when `5*a*e*j-m` divides `t+j`. -/
theorem minus_of_common_divisor {p Q a e d m t j c : ℕ}
    (hp : p + 4 = 25 * Q) (ha : 0 < a) (he : 0 < e)
    (hd : d * m = 105 * a * e ^ 2 + 1) (ht : 25 * e * (Q - 1) = d * t)
    (hb : 21 * e < j * d)
    (hc : (5 * a * e * j - m) * c = t + j) :
    Witness p a (j * d - 21 * e) c e := by
  let b := j * d - 21 * e
  have hb' : b + 21 * e = j * d := by dsimp [b]; omega
  have hbpos : 0 < b := by omega
  have hj : 0 < j := by
    by_contra! hn
    simp [show j = 0 by omega] at hb
  have hcpos : 0 < c := by
    by_contra! hn
    rw [show c = 0 by omega, Nat.mul_zero] at hc
    omega
  have hcoef : 5 * a * e * b = d * (5 * a * e * j - m) + 1 := by
    have hmul : 5 * a * e * b + 105 * a * e ^ 2 = d * (5 * a * e * j) := by
      calc
        _ = (5 * a * e) * (b + 21 * e) := by ring
        _ = _ := by rw [hb']; ring
    have hdpos : 0 < d := by
      by_contra! hn
      simp [show d = 0 by omega] at hd
    have hpos : 0 < 5 * a * e * b := by positivity
    have hm := Nat.le_of_mul_le_mul_left (show d * m ≤ d * (5 * a * e * j) by omega) hdpos
    have h := congrArg (d * ·) (Nat.sub_add_cancel hm)
    rw [Nat.mul_add, hd] at h
    omega
  have hshift : p * e + b = d * (t + j) := by
    have hp' : p = 25 * (Q - 1) + 21 := by omega
    calc
      _ = 25 * e * (Q - 1) + (b + 21 * e) := by rw [hp']; ring
      _ = _ := by rw [ht, hb']; ring
  exact witness_of_balance (by omega) ha hbpos hcpos he
    (balance_of_factors hcoef hshift hc)

/-- A common divisor of `145*a*e²-1` and `25*e*(Q+1)` with quotients
`m,t` gives the plus construction when `5*a*e*j+m` divides `t+j`. -/
theorem plus_of_common_divisor {p Q a e d m t j c : ℕ}
    (hp : p + 4 = 25 * Q) (ha : 0 < a) (he : 0 < e)
    (hd : d * m + 1 = 145 * a * e ^ 2) (ht : 25 * e * (Q + 1) = d * t)
    (hj : 0 < j) (hc : (5 * a * e * j + m) * c = t + j) :
    Witness p a (j * d + 29 * e) c e := by
  let b := j * d + 29 * e
  have hbpos : 0 < b := by dsimp [b]; omega
  have hcpos : 0 < c := by
    by_contra! hn
    rw [show c = 0 by omega, Nat.mul_zero] at hc
    omega
  have hcoef : 5 * a * e * b = d * (5 * a * e * j + m) + 1 := by
    calc
      _ = d * (5 * a * e * j) + 145 * a * e ^ 2 := by dsimp [b]; ring
      _ = _ := by rw [← hd, Nat.mul_add, Nat.add_assoc]
  have hshift : p * e + b = d * (t + j) := by
    have hp' : p + 29 = 25 * (Q + 1) := by omega
    calc
      _ = (p + 29) * e + j * d := by dsimp [b]; ring
      _ = 25 * e * (Q + 1) + j * d := by rw [hp']; ring
      _ = _ := by rw [ht]; ring
  exact witness_of_balance (by omega) ha hbpos hcpos he
    (balance_of_factors hcoef hshift hc)

private theorem four_mul_le_minus {a e : ℕ} (ha : 0 < a) (he : 0 < e) :
    4 * e ≤ 5 * a * e - 1 := by
  have hae : e ≤ a * e := by simpa using Nat.mul_le_mul_right e ha
  have he₁ : 1 ≤ e := he
  rw [mul_assoc]
  omega

private theorem minus_t_pos {a e t c : ℕ} (ha : 0 < a) (he : 0 < e)
    (hc : (5 * a * e - 1) * c = 25 * e * t + 1) : 0 < t := by
  have hcoef := four_mul_le_minus ha he
  by_contra! hn
  rw [show t = 0 by omega, Nat.mul_zero, Nat.zero_add] at hc
  have hcle := Nat.le_of_dvd (by decide : 0 < 1) (show 5 * a * e - 1 ∣ 1 from ⟨c, hc.symm⟩)
  omega

private theorem le_square_product {a e : ℕ} (ha : 0 < a) (he : 0 < e) :
    a ≤ a * e ^ 2 ∧ e ≤ a * e ^ 2 := by
  constructor
  · simpa using Nat.mul_le_mul_left a (pow_pos he 2)
  · have hae : e ≤ a * e := by simpa using Nat.mul_le_mul_right e ha
    rw [pow_two, ← mul_assoc]
    exact hae.trans (by simpa using Nat.mul_le_mul_left (a * e) he)

/-- The minus construction with `d = 105*a*e²+1` and `b = d-21*e`. -/
theorem minus {Q a e d t c : ℕ} (ha : 0 < a) (he : 0 < e)
    (hd : d = 105 * a * e ^ 2 + 1) (ht : Q - 1 = d * t)
    (hc : (5 * a * e - 1) * c = 25 * e * t + 1) :
    Witness (25 * Q - 4) a (d - 21 * e) c e := by
  have htpos := minus_t_pos ha he hc
  have hdt : 0 < d * t := Nat.mul_pos (by omega) htpos
  have hmargin : 21 * e < d := by
    have hsq := (le_square_product ha he).2
    rw [mul_assoc] at hd
    omega
  simpa only [Nat.one_mul, Nat.mul_one] using
    (minus_of_common_divisor (p := 25 * Q - 4) (Q := Q) (j := 1) (m := 1)
      (t := 25 * e * t) (by omega) ha he (by simpa using hd)
      (by rw [ht]; ring) (by simpa using hmargin) (by simpa using hc))

/-- The plus construction with `d = 145*a*e²-1` and `b = d+29*e`. -/
theorem plus {Q a e d t c : ℕ} (ha : 0 < a) (he : 0 < e)
    (hd : d = 145 * a * e ^ 2 - 1) (ht : Q + 1 = d * t)
    (hc : (5 * a * e + 1) * c = 25 * e * t + 1) :
    Witness (25 * Q - 4) a (d + 29 * e) c e := by
  have hbig : 0 < a * e ^ 2 := by positivity
  have hd' : d + 1 = 145 * a * e ^ 2 := by
    simp only [mul_assoc] at hd ⊢
    omega
  have htpos : 0 < t := Nat.pos_of_mul_pos_left (show 0 < d * t by omega)
  have hQ : 0 < Q := by
    have hdle : d ≤ d * t := by simpa using Nat.mul_le_mul_left d htpos
    rw [mul_assoc] at hd'
    omega
  simpa only [Nat.one_mul, Nat.mul_one] using
    (plus_of_common_divisor (p := 25 * Q - 4) (Q := Q) (j := 1) (m := 1)
      (t := 25 * e * t) (by omega) ha he (by simpa using hd')
      (by rw [ht]; ring) (by decide) (by simpa using hc))

private theorem quotient_lt_neighbor {d t e f c : ℕ} (he : 0 < e) (ht : 0 < t)
    (hd : 9 ≤ d) (hf : 4 * e ≤ f) (hc : f * c = 25 * e * t + 1) :
    c < d * t - 1 := by
  have hte := Nat.mul_pos he ht
  have hbound : (4 * e) * c ≤ (4 * e) * (7 * t) := calc
    _ ≤ f * c := Nat.mul_le_mul_right c hf
    _ = 25 * (e * t) + 1 := by rw [hc]; ring
    _ ≤ 28 * (e * t) := by omega
    _ = _ := by ring
  have hc₇ := Nat.le_of_mul_le_mul_left hbound (show 0 < 4 * e by omega)
  have hdt := Nat.mul_le_mul_right t hd
  omega

private theorem not_dvd_of_pos_of_lt {Q n : ℕ} (hn : 0 < n) (hlt : n < Q) : ¬ Q ∣ n :=
  fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hn hd)

private theorem denominators_avoid {Q a b c e : ℕ} (hQ : Q.Prime) (hQ₄ : 4 < Q)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (haQ : a < Q) (hcQ : c < Q) (heQ : e < Q)
    (hbQ : ¬ Q ∣ b) :
    let p := 25 * Q - 4
    (¬ Q ∣ a * b * c) ∧ (¬ Q ∣ p * a * e * b) ∧ (¬ Q ∣ p * a * e * c) := by
  let p := 25 * Q - 4
  have hpQ : ¬ Q ∣ p := by
    intro hp
    have hd : Q ∣ p + 4 := ⟨25, by dsimp [p]; omega⟩
    exact not_dvd_of_pos_of_lt (by decide : 0 < 4) hQ₄ ((Nat.dvd_add_iff_right hp).mpr hd)
  change (¬ Q ∣ a * b * c) ∧ (¬ Q ∣ p * a * e * b) ∧ (¬ Q ∣ p * a * e * c)
  simp [hQ.dvd_mul, hpQ, hbQ, not_dvd_of_pos_of_lt ha haQ, not_dvd_of_pos_of_lt hc hcQ,
    not_dvd_of_pos_of_lt he heQ]

/-- All three denominators of the minus construction avoid a prime `Q`. -/
theorem minus_denominators_avoid {Q a e d t c : ℕ} (hQ : Q.Prime) (ha : 0 < a) (he : 0 < e)
    (hd : d = 105 * a * e ^ 2 + 1) (ht : Q - 1 = d * t)
    (hc : (5 * a * e - 1) * c = 25 * e * t + 1) :
    let p := 25 * Q - 4
    let b := d - 21 * e
    (¬ Q ∣ a * b * c) ∧ (¬ Q ∣ p * a * e * b) ∧ (¬ Q ∣ p * a * e * c) := by
  have hw := minus ha he hd ht hc
  have htpos := minus_t_pos ha he hc
  have hdle : d ≤ d * t := by simpa using Nat.mul_le_mul_left d htpos
  obtain ⟨ha_le, he_le⟩ := le_square_product ha he
  rw [mul_assoc] at hd
  have hcQ := quotient_lt_neighbor he htpos (by omega : 9 ≤ d) (four_mul_le_minus ha he) hc
  exact denominators_avoid hQ (by omega) ha hw.c_pos he (by omega) (by omega) (by omega)
    (not_dvd_of_pos_of_lt hw.b_pos (by omega))

/-- All three denominators of the plus construction avoid a prime `Q`. -/
theorem plus_denominators_avoid {Q a e d t c : ℕ} (hQ : Q.Prime) (ha : 0 < a) (he : 0 < e)
    (hd : d = 145 * a * e ^ 2 - 1) (ht : Q + 1 = d * t)
    (hc : (5 * a * e + 1) * c = 25 * e * t + 1) :
    let p := 25 * Q - 4
    let b := d + 29 * e
    (¬ Q ∣ a * b * c) ∧ (¬ Q ∣ p * a * e * b) ∧ (¬ Q ∣ p * a * e * c) := by
  have hw := plus ha he hd ht hc
  have htpos : 0 < t := Nat.pos_of_mul_pos_left (show 0 < d * t by omega)
  have hdle : d ≤ d * t := by simpa using Nat.mul_le_mul_left d htpos
  obtain ⟨ha_le, he_le⟩ := le_square_product ha he
  rw [mul_assoc] at hd
  have hf : 4 * e ≤ 5 * a * e + 1 := by
    have h := four_mul_le_minus ha he
    omega
  have hcQ := quotient_lt_neighbor he htpos (by omega : 9 ≤ d) hf hc
  refine denominators_avoid hQ (by omega) ha hw.c_pos he (by omega) (by omega) (by omega) ?_
  intro hbQ
  by_cases h : t = 1
  · simp [h] at ht
    rw [show d + 29 * e = Q + (29 * e + 1) by omega] at hbQ
    have hrem : 29 * e + 1 < Q := by omega
    exact not_dvd_of_pos_of_lt (by omega) hrem ((Nat.dvd_add_iff_right (dvd_refl Q)).mpr hbQ)
  · have hle := Nat.mul_le_mul_left d (show 2 ≤ t by omega)
    rw [Nat.mul_comm d 2] at hle
    exact not_dvd_of_pos_of_lt hw.b_pos (by omega) hbQ

#print axioms Witness.hasSierpinskiDecomposition
#print axioms minus_of_common_divisor
#print axioms plus_of_common_divisor
#print axioms minus
#print axioms plus
#print axioms minus_denominators_avoid
#print axioms plus_denominators_avoid

end SierpinskiQFreeVariableDivisor
