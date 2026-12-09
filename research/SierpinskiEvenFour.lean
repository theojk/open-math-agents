import SierpinskiIndexEleven

/-! The even-index branch for prime denominators congruent to six modulo 23. -/

namespace SierpinskiEvenFour

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiSemiprimeIndexCover (Row)

/-- The four remaining even index classes modulo 899149350. -/
def residues : List ℕ := [128507412, 149417862, 407553762, 428464212]

private def row86 : Row := ⟨86, 2, false, [1], [37151, 1596504], [344], [108, 4641], [3]⟩

private theorem row86_valid : row86.Valid 278460 := by
  decide +kernel

/-- Of the even lifts divisible by 11, two hit the row modulo 86 and four remain. -/
private theorem lift_table : ∀ r ∈ SierpinskiOddThree.residues, ∀ j ∈ List.range 22,
    let a := 12 + 75 * (r + 544939 * j)
    a % 2 = 0 → a % 11 = 0 → a % 86 = 2 ∨ a ∈ residues := by
  decide +kernel

/-- A prime in the mod-23 branch with even index has a normal form or lies in one
of the four remaining index classes modulo 899149350. -/
theorem normalForm_or_even_residue {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) (he : t % 2 = 0) :
    NormalForm (1 + 278460 * t) ∨ t % 899149350 ∈ residues := by
  rcases SierpinskiIndexEleven.normalForm_or_eleven hp h23 with hn | h11
  · exact Or.inl hn
  rcases SierpinskiOddThree.normalForm_or_indexResidues hp h23 with hn | ⟨m, ht, hm⟩
  · exact Or.inl hn
  let a := m % (22 * 544939)
  have ha : a < 22 * 544939 := Nat.mod_lt m (by decide)
  have har : a % 544939 = m % 544939 := Nat.mod_mod_of_dvd m (by decide)
  have haj : a / 544939 < 22 := Nat.div_lt_of_lt_mul ha
  have hindex : t % 899149350 = 12 + 75 * a := by
    have hsplit : a + (22 * 544939) * (m / (22 * 544939)) = m := Nat.mod_add_div m _
    have h : 12 + 75 * a + 899149350 * (m / (22 * 544939)) = t := by
      calc
        _ = 12 + 75 * (a + (22 * 544939) * (m / (22 * 544939))) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
        _ = t := by rw [hsplit, ht]
    have hbound : 12 + 75 * a < 899149350 := calc
      12 + 75 * a ≤ 12 + 75 * (22 * 544939 - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 75 (Nat.le_pred_of_lt ha)) 12
      _ < 899149350 := by decide
    rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
  have htab := lift_table (a % 544939) (har.symm ▸ hm) (a / 544939) (List.mem_range.mpr haj)
  dsimp only at htab
  rw [Nat.mod_add_div a 544939, ← hindex] at htab
  have h2' : t % 899149350 % 2 = 0 := (Nat.mod_mod_of_dvd t (by decide)).trans he
  have h11' : t % 899149350 % 11 = 0 :=
    (Nat.mod_mod_of_dvd t (by decide)).trans (Nat.mod_eq_zero_of_dvd h11)
  rcases htab h2' h11' with hrow | hr
  · left
    apply Row.sound_of_mod row86_valid
    exact (Nat.mod_mod_of_dvd t (by decide : 86 ∣ 899149350)).symm.trans hrow
  · exact Or.inr hr

/-- The four classes project to two modulo 6201030 and have indices divisible by 1254. -/
theorem index_constraints_of_mem_residues {t : ℕ} (ht : t % 899149350 ∈ residues) :
    t % 6201030 ∈ ([593142, 4486812] : List ℕ) ∧ 1254 ∣ t := by
  have htable : ∀ r ∈ residues, r % 6201030 ∈ ([593142, 4486812] : List ℕ) ∧
      r % 1254 = 0 := by decide +kernel
  have h := htable _ ht
  rw [Nat.mod_mod_of_dvd t (by decide : 6201030 ∣ 899149350),
    Nat.mod_mod_of_dvd t (by decide : 1254 ∣ 899149350)] at h
  exact ⟨h.1, Nat.dvd_of_mod_eq_zero h.2⟩

#print axioms normalForm_or_even_residue
#print axioms index_constraints_of_mem_residues

end SierpinskiEvenFour
