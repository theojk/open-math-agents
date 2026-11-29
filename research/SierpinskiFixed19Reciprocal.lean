import SierpinskiFixed19Classification

namespace SierpinskiFixed19

/-- When `V % 19 = 1`, the two gap-19 divisor targets coincide. Reducing the
ratio of a divisor `d` to `4 * V` gives positive `u, v` whose product divides
`4 * V` and whose sum is divisible by 19. Conversely, if `4 * V = u * v * w`,
the complementary divisors are `u ^ 2 * w` and `v ^ 2 * w`. -/
theorem divisor_offsets_iff_reciprocal_pair {V : Nat} (hV : V % 19 = 1) :
    (∃ d : Nat, d ∣ (4 * V) ^ 2 ∧ (19 ∣ 4 * V + d ∨ 19 ∣ 5 * d + 1)) ↔
      ∃ u v : Nat, 0 < u ∧ 0 < v ∧ u * v ∣ 4 * V ∧ 19 ∣ u + v := by
  let M := 4 * V
  change (∃ d : Nat, d ∣ M ^ 2 ∧ (19 ∣ M + d ∨ 19 ∣ 5 * d + 1)) ↔
    ∃ u v : Nat, 0 < u ∧ 0 < v ∧ u * v ∣ M ∧ 19 ∣ u + v
  have hMmod : M % 19 = 4 := by dsimp [M]; omega
  have hM : 0 < M := by omega
  have hcop : Nat.Coprime 19 M := (by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr
    (by simp [Nat.dvd_iff_mod_eq_zero, hMmod])
  have targets_eq (d : Nat) : (19 ∣ M + d) ↔ (19 ∣ 5 * d + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hMmod, Nat.dvd_iff_mod_eq_zero]
    omega
  constructor
  · rintro ⟨d, hd, htarget⟩
    have hsum : 19 ∣ M + d := htarget.elim id (targets_eq d).mpr
    obtain ⟨g, u, v, hg, huv, hdu, hMv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right d hM)
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pow_pos_iff.mpr (Or.inl hM))
    have hu : 0 < u := Nat.pos_of_dvd_of_pos ⟨g, hdu⟩ hdpos
    have hv : 0 < v := Nat.pos_of_dvd_of_pos ⟨g, hMv⟩ hM
    have hug : u ∣ g := by
      have hdiv : u * g ∣ (g * v ^ 2) * g := by
        rw [show (g * v ^ 2) * g = (v * g) ^ 2 by ring1]
        simpa only [hdu, hMv] using hd
      exact (huv.pow_right 2).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg hdiv)
    have hgM : g ∣ M := ⟨v, hMv.trans (Nat.mul_comm v g)⟩
    refine ⟨u, v, hu, hv, ?_, ?_⟩
    · rw [hMv, Nat.mul_comm v g]
      exact Nat.mul_dvd_mul_right hug v
    · rw [hMv, hdu, ← Nat.add_mul, Nat.add_comm v u] at hsum
      exact (Nat.Coprime.coprime_dvd_right hgM hcop).dvd_of_dvd_mul_right hsum
  · rintro ⟨u, v, _, _, ⟨w, hw⟩, hsum⟩
    refine ⟨u ^ 2 * w, ⟨v ^ 2 * w, ?_⟩, Or.inl ?_⟩
    · rw [hw]
      ring1
    · rw [hw, show u * v * w + u ^ 2 * w = (u + v) * (u * w) by ring1]
      exact Nat.dvd_mul_right_of_dvd hsum _

#print axioms divisor_offsets_iff_reciprocal_pair

end SierpinskiFixed19
