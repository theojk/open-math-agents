import SierpinskiFixedDenominator

/-! Exact prime-divisor tests for offset 24. -/

namespace SierpinskiOffset24

def S1 : List ℕ := [1, 5, 7, 11]

def S2 : List ℕ := [1, 5, 13, 17]

/-- Each of the two residue lists omits at least one prime divisor of M. -/
def PrimeDivisorCriterion (M : ℕ) : Prop :=
  (∃ q : ℕ, Nat.Prime q ∧ q ∣ M ∧ q % 24 ∉ S1) ∧
  (∃ t : ℕ, Nat.Prime t ∧ t ∣ M ∧ t % 24 ∉ S2)

private theorem s1_mul {a b : ℕ} (ha : a ∈ S1) (hb : b ∈ S1) :
    (a * b) % 24 ∈ S1 := by
  simp [S1] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> decide

private theorem s2_mul {a b : ℕ} (ha : a ∈ S2) (hb : b ∈ S2) :
    (a * b) % 24 ∈ S2 := by
  simp [S2] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> decide

private theorem unit_residue {n : ℕ} (h : Nat.Coprime 24 n) :
    n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨
    n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by
  have htwo := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 24) h)
  have hthree := Nat.prime_three.coprime_iff_not_dvd.mp
    (Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 24) h)
  omega

-- Induct on the divisor, as in the private divisor_residue lemma of SierpinskiSmallOffsets.
private theorem divisor_residue {n d : ℕ} {S : List ℕ}
    (hone : 1 ∈ S) (hmul : ∀ {a b}, a ∈ S → b ∈ S → (a * b) % 24 ∈ S)
    (hn : 0 < n) (hd : d ∣ n)
    (hprimes : ∀ q, Nat.Prime q → q ∣ n → q % 24 ∈ S) : d % 24 ∈ S := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd_one : d = 1
    · simpa [hd_one] using hone
    obtain ⟨q, hq, e, he⟩ := Nat.exists_prime_and_dvd hd_one
    have hen : e ∣ n := dvd_trans (he.symm ▸ Nat.dvd_mul_left e q) hd
    have hepos := Nat.pos_of_dvd_of_pos hen hn
    have helt : e < d := by
      rw [he]
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hepos
    rw [he, Nat.mul_mod]
    exact hmul (hprimes q hq (dvd_trans ⟨e, he⟩ hd)) (ih e helt hen)

private theorem mul_residue_of_sum {M d : ℕ} (hcop : Nat.Coprime 24 M)
    (hsum : 24 ∣ M + d) : (M * d) % 24 = 23 := by
  have hres := unit_residue hcop
  rw [Nat.mul_mod]
  rcases hres with h | h | h | h | h | h | h | h <;> rw [h] <;> omega

private theorem no_targets_of_prime_residues {M : ℕ} {S : List ℕ}
    (hM : 0 < M) (hcop : Nat.Coprime 24 M)
    (hone : 1 ∈ S) (hmul : ∀ {a b}, a ∈ S → b ∈ S → (a * b) % 24 ∈ S)
    (h19 : 19 ∉ S) (h23 : 23 ∉ S)
    (hprimes : ∀ q, Nat.Prime q → q ∣ M → q % 24 ∈ S) :
    ¬ ∃ d : ℕ, d ∣ M ^ 2 ∧ (24 ∣ M + d ∨ 24 ∣ 5 * d + 1) := by
  rintro ⟨d, hd, htarget⟩
  have hdres := divisor_residue hone @hmul (Nat.pow_pos hM) hd
    (fun q hq hqd => hprimes q hq (hq.dvd_of_dvd_pow hqd))
  rcases htarget with hsum | hlinear
  · have hMres := divisor_residue hone @hmul hM (dvd_refl M) hprimes
    have hprod := hmul hMres hdres
    rw [← Nat.mul_mod, mul_residue_of_sum hcop hsum] at hprod
    exact h23 hprod
  · rw [show d % 24 = 19 by omega] at hdres
    exact h19 hdres

private theorem targets_of_divisor {M u : ℕ} (hu : u ∣ M)
    (hres : u % 24 = 19 ∨ u % 24 = 23) :
    ∃ d : ℕ, d ∣ M ^ 2 ∧ (24 ∣ M + d ∨ 24 ∣ 5 * d + 1) := by
  rcases hres with h19 | h23
  · exact ⟨u, dvd_trans hu (by rw [pow_two]; exact Nat.dvd_mul_right M M), Or.inr (by omega)⟩
  · refine ⟨M * u, by rw [pow_two]; exact Nat.mul_dvd_mul_left M hu, Or.inl ?_⟩
    rw [Nat.add_comm, ← Nat.mul_add_one]
    exact Nat.dvd_mul_left_of_dvd (by omega : 24 ∣ u + 1) M

/-- The two divisor targets at offset 24 succeed exactly when both lists
have a prime divisor of M outside them. -/
theorem offsets_iff_prime_divisors {M : ℕ} (hM : 0 < M) (hcop : Nat.Coprime 24 M) :
    (∃ d : ℕ, d ∣ M ^ 2 ∧ (24 ∣ M + d ∨ 24 ∣ 5 * d + 1)) ↔
      PrimeDivisorCriterion M := by
  constructor
  · intro hw
    constructor
    · by_contra! h
      exact no_targets_of_prime_residues hM hcop (by decide) @s1_mul
        (by decide) (by decide) h hw
    · by_contra! h
      exact no_targets_of_prime_residues hM hcop (by decide) @s2_mul
        (by decide) (by decide) h hw
  · rintro ⟨⟨q, hq, hqM, hqout⟩, ⟨t, ht, htM, htout⟩⟩
    by_cases hqres : q % 24 = 19 ∨ q % 24 = 23
    · exact targets_of_divisor hqM hqres
    by_cases htres : t % 24 = 19 ∨ t % 24 = 23
    · exact targets_of_divisor htM htres
    have hqcases := unit_residue (Nat.Coprime.coprime_dvd_right hqM hcop)
    have htcases := unit_residue (Nat.Coprime.coprime_dvd_right htM hcop)
    simp [S1] at hqout
    simp [S2] at htout
    have hqpair : q % 24 = 13 ∨ q % 24 = 17 := by omega
    have htpair : t % 24 = 7 ∨ t % 24 = 11 := by omega
    have hne : q ≠ t := by rintro rfl; omega
    apply targets_of_divisor (Nat.Prime.dvd_mul_of_dvd_ne hne hq ht hqM htM)
    rw [Nat.mul_mod]
    rcases hqpair with h | h <;> rcases htpair with ht' | ht' <;> rw [h, ht'] <;> decide

private theorem coprime_of_residue {n r : ℕ} (hn : n % 24 = r)
    (hr : Nat.Coprime 24 r) : Nat.Coprime 24 n := by
  change Nat.gcd 24 n = 1
  rw [Nat.gcd_rec, hn, Nat.gcd_comm]
  exact hr

private theorem mod_one_of_progression {p k : ℕ} (hk : k ∣ 278460)
    (hclass : p % 278460 = 1) : p % k = 1 % k := by
  rw [← Nat.mod_mod_of_dvd p hk, hclass]

/-- The literal first denominator (p + 24) / 5 extends to a decomposition
exactly when its prime divisors satisfy both residue tests. -/
theorem fixed_denominator_iff_prime_divisors {p : ℕ} (hp : Nat.Prime p)
    (hclass : p % 278460 = 1) :
    let M := (p + 24) / 5
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      PrimeDivisorCriterion M := by
  dsimp only
  have hp5 : p % 5 = 1 := mod_one_of_progression (by decide) hclass
  have hp12 : p % 12 = 1 := mod_one_of_progression (by decide) hclass
  clear hclass
  have hpiv : 5 * ((p + 24) / 5) = p + 24 := by omega
  have hM : 0 < (p + 24) / 5 := by omega
  have hres : p % 24 = 1 ∨ p % 24 = 13 := by omega
  have hcop_p : Nat.Coprime 24 p := by
    rcases hres with h | h <;> exact coprime_of_residue h (by decide)
  have hcop_M : Nat.Coprime 24 ((p + 24) / 5) := by
    rcases hres with h | h
    · exact coprime_of_residue (show ((p + 24) / 5) % 24 = 5 by omega) (by decide)
    · exact coprime_of_residue (show ((p + 24) / 5) % 24 = 17 by omega) (by decide)
  exact (SierpinskiFixedDenominator.fixed_denominator_iff_offsets hp (by decide)
    hM hcop_p hcop_M hpiv).trans (offsets_iff_prime_divisors hM hcop_M)

/-- At residue 17, M already forces a prime divisor outside S1, while
S2 consists of the unit residues that are 1 modulo 4. -/
theorem prime_divisor_criterion_iff_mod4_of_mod24_eq17 {M : ℕ} (hM : M % 24 = 17) :
    PrimeDivisorCriterion M ↔ ∃ t : ℕ, Nat.Prime t ∧ t ∣ M ∧ t % 4 = 3 := by
  have hcop := coprime_of_residue hM (by decide)
  have hfirst : ∃ q : ℕ, Nat.Prime q ∧ q ∣ M ∧ q % 24 ∉ S1 := by
    by_contra! hprimes
    have hres := divisor_residue (by decide) @s1_mul (show 0 < M by omega)
      (dvd_refl M) hprimes
    rw [hM] at hres
    exact (by decide : 17 ∉ S1) hres
  have hsecond {t : ℕ} (ht : t ∣ M) : t % 24 ∉ S2 ↔ t % 4 = 3 := by
    have hres := unit_residue (Nat.Coprime.coprime_dvd_right ht hcop)
    simp [S2]
    omega
  constructor
  · rintro ⟨_, t, ht, htM, htout⟩
    exact ⟨t, ht, htM, (hsecond htM).mp htout⟩
  · rintro ⟨t, ht, htM, htmod⟩
    exact ⟨hfirst, t, ht, htM, (hsecond htM).mpr htmod⟩

/-- For p ≡ 13 mod 24, a prime divisor of M congruent to 3 mod 4
is both necessary and sufficient. -/
theorem fixed_denominator_iff_prime_divisor_mod4 {p : ℕ} (hp : Nat.Prime p)
    (hclass : p % 278460 = 1) (hres : p % 24 = 13) :
    let M := (p + 24) / 5
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z)) ↔
      ∃ t : ℕ, Nat.Prime t ∧ t ∣ M ∧ t % 4 = 3 := by
  have hfixed := fixed_denominator_iff_prime_divisors hp hclass
  have hp5 : p % 5 = 1 := mod_one_of_progression (by decide) hclass
  clear hclass
  exact hfixed.trans (prime_divisor_criterion_iff_mod4_of_mod24_eq17 (by omega))

/-- The Type I denominator p * ((24p + 1) / 5) leaves 24/M for the
other two terms. Here M ≡ 5 mod 24, so the first divisor target alone
gives the same prime-divisor criterion. -/
theorem typeI_iff_prime_divisors {p : ℕ} (hp : p % 5 = 1) :
    let M := (24 * p + 1) / 5
    SierpinskiFixedDenominator.TwoTerms 24 M ↔ PrimeDivisorCriterion M := by
  dsimp only
  have hM : 0 < (24 * p + 1) / 5 := by omega
  have hres : ((24 * p + 1) / 5) % 24 = 5 := by omega
  have hcop := coprime_of_residue hres (by decide)
  rw [SierpinskiFixedDenominator.twoTerms_iff_divisor (by decide) hM hcop,
    ← offsets_iff_prime_divisors hM hcop]
  constructor
  · rintro ⟨d, hd, hsum⟩
    exact ⟨d, hd, Or.inl hsum⟩
  · rintro ⟨d, hd, hsum | hlinear⟩
    · exact ⟨d, hd, hsum⟩
    · exact ⟨d, hd, by omega⟩

/-- Every p congruent to 1021 modulo 1320, including the prime-tuple
progression, splits at the literal offset 24 using the divisor 11 of M. -/
theorem decomposition_on_1021 {p : ℕ} (hp : p % 1320 = 1021) :
    let M := (p + 24) / 5
    let w := (p + 11) / 24
    let y := M * w
    let z := p * (M / 11) * w
    0 < M ∧ 0 < y ∧ 0 < z ∧ 5 * M * y * z = p * (M * y + M * z + y * z) := by
  let n := p / 1320
  have hp' : p = 1320 * n + 1021 := by dsimp [n]; omega
  have hM : (p + 24) / 5 = 264 * n + 209 := by omega
  have hw : (p + 11) / 24 = 55 * n + 43 := by omega
  have hdiv : (264 * n + 209) / 11 = 24 * n + 19 := by omega
  dsimp only
  rw [hM, hw, hdiv, hp']
  refine ⟨by omega, Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), by ring1⟩

#print axioms decomposition_on_1021

#print axioms offsets_iff_prime_divisors
#print axioms fixed_denominator_iff_prime_divisors
#print axioms fixed_denominator_iff_prime_divisor_mod4
#print axioms typeI_iff_prime_divisors

end SierpinskiOffset24
