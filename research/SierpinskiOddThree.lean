import SierpinskiIndex115
import SierpinskiCrossModulus

/-! The cofactor-five residue reduction on the branch `p % 23 = 6`. -/

namespace SierpinskiOddThree

open SierpinskiFiveCofactor (NormalForm normalForm_of_dvd25_add_four)
open SierpinskiCrossModulus (exceptions38 restrictions38)

/-- Cofactor indices surviving the cross-modulus cover when `p % 23 = 6`. -/
def residues : List ℕ := [2577, 78615, 263466, 357421, 453561, 529599]

private theorem filter38 :
    exceptions38.filter (fun r => (3341521 + 20884500 * r) % 23 == 6) = residues := by
  decide

private theorem index115 {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) (hn : ¬ NormalForm (1 + 278460 * t)) :
    t % 115 = 87 := by
  have ht23 : t % 23 = 18 := by omega
  rcases (SierpinskiIndex115.normalForm_or_index115 hp).resolve_left hn with hd | hr
  · have := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [← Nat.mod_mod_of_dvd t (by decide : 23 ∣ 115)] at ht23
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr <;> omega

/-- For primes in this branch, the cofactor index has six possible residues
if the prime has no normal form. -/
theorem normalForm_or_indexResidues {t : ℕ} (hp : (1 + 278460 * t).Prime)
    (h23 : (1 + 278460 * t) % 23 = 6) :
    NormalForm (1 + 278460 * t) ∨ ∃ m : ℕ, t = 12 + 75 * m ∧ m % 544939 ∈ residues := by
  let p := 1 + 278460 * t
  change p.Prime at hp
  change p % 23 = 6 at h23
  by_cases hn : NormalForm p
  · exact Or.inl hn
  have ht115 := index115 hp h23 hn
  have ht5 : t % 5 = 2 := by
    rw [← Nat.mod_mod_of_dvd t (by decide : 5 ∣ 115), ht115]
  have h25 : 25 ∣ p + 4 := Nat.dvd_of_mod_eq_zero (by dsimp [p]; omega)
  have hbase : p % 278460 = 1 := by simp [p, Nat.add_mul_mod_self_left]
  have hresidue : p % 20884500 = 3341521 := Classical.byContradiction fun h =>
    hn (normalForm_of_dvd25_add_four hbase h25 h)
  let m := p / 20884500
  have hp' : p = 3341521 + 20884500 * m := by
    simpa only [hresidue, m] using (Nat.mod_add_div p 20884500).symm
  have ht : t = 12 + 75 * m := by
    change 1 + 278460 * t = 3341521 + 20884500 * m at hp'
    omega
  rw [hp'] at hp hn h23
  have hm := (restrictions38 hp hn).2
  have hmod : (m % 544939) ≡ m [MOD 23] := Nat.mod_mod_of_dvd m (by decide)
  have hbranch : (3341521 + 20884500 * (m % 544939)) % 23 = 6 := calc
    _ = (3341521 + 20884500 * m) % 23 := (hmod.mul_left 20884500).add_left 3341521
    _ = 6 := h23
  right
  refine ⟨m, ht, ?_⟩
  rw [← filter38, List.mem_filter]
  exact ⟨hm, by simp [hbranch]⟩

#print axioms normalForm_or_indexResidues

end SierpinskiOddThree
