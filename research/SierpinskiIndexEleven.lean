import SierpinskiOddThree
import SierpinskiSemiprimeRow
import SierpinskiPrimeNormalForm

/-! The mod-23 branch forces `11 ∣ t` for a counterexample at `1 + 278460 * t`.
The cover uses cc1's four new identities and five rows from `SierpinskiOddIndexCover`.
-/

namespace SierpinskiIndexEleven

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)
open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

private def rows : List Row := [
  -- The five rows from SierpinskiOddIndexCover whose periods divide 72105.
  ⟨627, 57, true, [22], [38814795, 426962718], [269], [144293, 1587222], [1]⟩,
  ⟨627, 285, true, [22], [6493181, 14284998], [9], [721467, 1587222], [1]⟩,
  ⟨627, 342, false, [1], [6348891, 11639628], [44], [144293, 264537], [3]⟩,
  ⟨627, 399, false, [4], [5555282, 8729721], [99], [56114, 88179], [1]⟩,
  ⟨14421, 7125, true, [1], [2277], [134], [17], [23351751, 47263944]⟩,
  ⟨55, 17, true, [1], [163532, 529074], [19], [8607, 27846], [110]⟩,
  ⟨55, 37, true, [110], [8785667, 13059774], [469], [18733, 27846], [1]⟩,
  ⟨253, 225, true, [2], [419087, 471240], [38099, 42840], [11], [569580, 640458]⟩,
  ⟨4807, 4066, false, [12], [33637, 39767], [3059], [11, 13], [561]⟩]

private theorem rows_ok : ∀ row ∈ rows, row.Valid 278460 ∧ row.period ∣ 72105 := by
  decide +kernel

/-- The six cofactor residues force `t % 115 = 87` and `57 ∣ t`,
combined as the single class `t % 6555 = 3192`. -/
private theorem index_congruence {m : ℕ} (hm : m % 544939 ∈ SierpinskiOddThree.residues) :
    (12 + 75 * m) % 6555 = 3192 := by
  have hrep : ∀ r ∈ SierpinskiOddThree.residues, (12 + 75 * r) % 6555 = 3192 := by
    decide +kernel
  have hstep : 12 + 75 * m = (12 + 75 * (m % 544939)) + 6555 * (6235 * (m / 544939)) := by
    have h := Nat.mod_add_div m 544939
    omega
  rw [hstep, Nat.add_mul_mod_self_left]
  exact hrep _ hm

/-- The eleven lifts modulo `72105 = lcm(57, 115, 11)`. -/
private theorem lift_table : ∀ j ∈ List.range 11,
    (3192 + 6555 * j) % 11 = 0 ∨ (1 + 278460 * (3192 + 6555 * j)) % 11 = 0 ∨
      ∃ row ∈ rows, (3192 + 6555 * j) % row.period = row.residue := by
  decide +kernel

private theorem normalForm_or_eleven_of_index {t : ℕ} (ht : t % 6555 = 3192)
    (hp11 : (1 + 278460 * t) % 11 ≠ 0) : NormalForm (1 + 278460 * t) ∨ 11 ∣ t := by
  let j := (t % 72105) / 6555
  have hj : j < 11 := by
    have hlt := Nat.mod_lt t (by decide : 0 < 72105)
    dsimp [j]
    omega
  have hmod : t % 72105 = 3192 + 6555 * j := by
    have h := Nat.mod_add_div (t % 72105) 6555
    rw [Nat.mod_mod_of_dvd _ (by decide : 6555 ∣ 72105), ht] at h
    exact h.symm
  rcases lift_table j (List.mem_range.mpr hj) with hd | hc | ⟨row, hrow, hr⟩
  · right
    apply Nat.dvd_of_mod_eq_zero
    rwa [← Nat.mod_mod_of_dvd t (by decide : 11 ∣ 72105), hmod]
  · exfalso
    apply hp11
    have h11 : t % 72105 ≡ t [MOD 11] := Nat.mod_mod_of_dvd t (by decide)
    exact ((h11.mul_left 278460).add_left 1).symm.trans (by rwa [hmod])
  · left
    obtain ⟨hv, hd⟩ := rows_ok row hrow
    apply Row.sound_of_mod hv
    rwa [← Nat.mod_mod_of_dvd t hd, hmod]

/-- A prime in the mod-23 branch has a normal form or its index is divisible by 11. -/
theorem normalForm_or_eleven {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) : NormalForm (1 + 278460 * t) ∨ 11 ∣ t := by
  rcases SierpinskiOddThree.normalForm_or_indexResidues hp h23 with hn | ⟨m, ht, hm⟩
  · exact Or.inl hn
  · apply normalForm_or_eleven_of_index (ht ▸ index_congruence hm)
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with hd | hd
    · exact (by decide : (11 : ℕ) ≠ 1) hd
    · rw [← hd] at h23
      exact (by decide : (11 : ℕ) % 23 ≠ 6) h23

/-- The same restriction for the official decomposition predicate. -/
theorem eleven_dvd_of_no_decomposition {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6)
    (hn : ¬ HasSierpinskiDecomposition (1 + 278460 * t)) : 11 ∣ t :=
  (normalForm_or_eleven hp h23).resolve_left fun hf =>
    hn ((SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp.pos).mpr
      (SierpinskiPrimeNormalForm.decomposition_of_normalForm hp.pos hf))

#print axioms normalForm_or_eleven
#print axioms eleven_dvd_of_no_decomposition

end SierpinskiIndexEleven
