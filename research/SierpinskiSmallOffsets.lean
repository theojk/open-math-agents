import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace SierpinskiSmallOffsets

private theorem divisor_residue {n m d : ℕ} {allowed : ℕ → Prop}
    (hone : allowed (1 % n))
    (hmul : ∀ a b, a < n → b < n → allowed a → allowed b → allowed ((a * b) % n))
    (hn : 0 < n) (hd : 0 < d) (hdm : d ∣ m)
    (hprimes : ∀ q, Nat.Prime q → q ∣ m → allowed (q % n)) : allowed (d % n) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd_one : d = 1
    · simpa [hd_one] using hone
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd_one
    have hqmod := hprimes q hq (dvd_trans hqd hdm)
    obtain ⟨e, he⟩ := hqd
    have hepos : 0 < e := by
      by_contra! h
      have : e = 0 := by omega
      simp [he, this] at hd
    have helt : e < d := by
      calc
        e = 1 * e := (Nat.one_mul e).symm
        _ < q * e := Nat.mul_lt_mul_of_pos_right hq.one_lt hepos
        _ = d := he.symm
    have hem : e ∣ m := dvd_trans (he.symm ▸ Nat.dvd_mul_left e q) hdm
    rw [he, Nat.mul_mod]
    exact hmul _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hqmod (ih e helt hepos hem)

private theorem residue_four_iff {r m : ℕ} (hr : r = 2 ∨ r = 3) (hm : m % 5 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ r * m ∧ d % 5 = 4) ↔
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ m ∧ q % 5 ≠ 1 := by
  constructor
  · rintro ⟨d, hd, hdm, hdmod⟩
    by_contra! hprimes
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdm
    have hbpos : 0 < b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hd
    have hbmod : b % 5 = 1 :=
      divisor_residue (allowed := fun a => a = 1) rfl
        (by rintro _ _ _ _ rfl rfl; rfl) (by decide) hbpos hb hprimes
    have hrprime : Nat.Prime r := by
      rcases hr with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    rcases (Nat.dvd_prime hrprime).mp ha with rfl | rfl
    · simp [hbmod] at hdmod
    · rw [Nat.mul_mod, hbmod] at hdmod
      rcases hr with rfl | rfl <;> contradiction
  · rintro ⟨q, _, hqm, hqmod⟩
    obtain ⟨e, he⟩ := show ∃ e, m = q * e from hqm
    have hproduct : (q % 5 * (e % 5)) % 5 = 1 := by
      simpa only [he, Nat.mul_mod q e 5] using hm
    have hqzero : q % 5 ≠ 0 := by
      intro h
      simp [h] at hproduct
    have hwitness (d : ℕ) (hd : d ∣ r * m) (hdmod : d % 5 = 4) :
        ∃ d : ℕ, 0 < d ∧ d ∣ r * m ∧ d % 5 = 4 :=
      ⟨d, by omega, hd, hdmod⟩
    by_cases hfour : q % 5 = 4
    · exact hwitness q (Nat.dvd_mul_left_of_dvd hqm r) hfour
    have hpair : (q % 5 = 2 ∧ e % 5 = 3) ∨ (q % 5 = 3 ∧ e % 5 = 2) := by
      have hcases : q % 5 = 2 ∨ q % 5 = 3 := by omega
      rcases hcases with h | h <;> rw [h] at hproduct <;> omega
    have htwo : q % 5 = r ∨ e % 5 = r := by omega
    rcases htwo with h | h
    · apply hwitness (r * q) (Nat.mul_dvd_mul_left r hqm)
      rw [Nat.mul_mod, h]
      rcases hr with rfl | rfl <;> rfl
    · have hem : e ∣ m := he.symm ▸ Nat.dvd_mul_left e q
      apply hwitness (r * e) (Nat.mul_dvd_mul_left r hem)
      rw [Nat.mul_mod, h]
      rcases hr with rfl | rfl <;> rfl

theorem add_one_iff (p : ℕ) (hp : p % 180 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ p + 1 ∧ 5 ∣ d + 1) ↔
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p + 1) / 2 ∧ q % 5 ≠ 1 := by
  have hfactor : p + 1 = 2 * ((p + 1) / 2) := by omega
  have hm : ((p + 1) / 2) % 5 = 1 := by omega
  rw [← residue_four_iff (Or.inl rfl) hm]
  constructor <;> rintro ⟨d, hd, hdiv, hmod⟩
  · exact ⟨d, hd, hfactor ▸ hdiv, by omega⟩
  · exact ⟨d, hd, hfactor.symm ▸ hdiv, by omega⟩

theorem add_two_iff (p : ℕ) (hp : p % 180 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ p + 2 ∧ 10 ∣ d + 1) ↔
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p + 2) / 3 ∧ q % 5 ≠ 1 := by
  have hfactor : p + 2 = 3 * ((p + 2) / 3) := by omega
  have hm : ((p + 2) / 3) % 5 = 1 := by omega
  rw [← residue_four_iff (Or.inr rfl) hm]
  constructor <;> rintro ⟨d, hd, hdiv, hmod⟩
  · exact ⟨d, hd, hfactor ▸ hdiv, by omega⟩
  · have hdvd : d ∣ p + 2 := hfactor.symm ▸ hdiv
    obtain ⟨e, he⟩ := hdvd
    have hodd : d % 2 = 1 := by
      have hproduct : (d % 2 * (e % 2)) % 2 = 1 := by
        rw [← Nat.mul_mod, ← he]
        omega
      by_contra! h
      have : d % 2 = 0 := by omega
      simp [this] at hproduct
    exact ⟨d, hd, ⟨e, he⟩, by omega⟩

private abbrev inK (a : ℕ) : Prop :=
  a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8

private abbrev outsideK (a : ℕ) : Prop :=
  a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 14

private theorem inK_mul : ∀ a b : Fin 15,
    inK a.val → inK b.val → inK ((a.val * b.val) % 15) := by decide

private theorem inverse_mod_fifteen : ∀ a b : Fin 15,
    (a.val * b.val) % 15 = 1 →
      (inK a.val ∨ outsideK a.val) ∧ (a.val = 13 → b.val = 7) := by decide

theorem add_three_iff (p : ℕ) (hp : p % 180 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ p + 3 ∧ 15 ∣ d + 1) ↔
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p + 3) / 4 ∧
        (q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14) := by
  let m := (p + 3) / 4
  have hfactor : p + 3 = 4 * m := by dsimp [m]; omega
  have hm : m % 15 = 1 := by dsimp [m]; omega
  have inverse {q e : ℕ} (he : m = q * e) :
      (inK (q % 15) ∨ outsideK (q % 15)) ∧ (q % 15 = 13 → e % 15 = 7) :=
    inverse_mod_fifteen ⟨q % 15, Nat.mod_lt _ (by decide)⟩
      ⟨e % 15, Nat.mod_lt _ (by decide)⟩
      (by simpa only [he, Nat.mul_mod q e 15] using hm)
  constructor
  · rintro ⟨d, hd, hdiv, hmod⟩
    by_contra hprimes
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp (hfactor ▸ hdiv)
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hx (by decide)
    have hxle := Nat.le_of_dvd (by decide : 0 < 4) hx
    have hxK : inK (x % 15) := by
      have hx_ne_three : x ≠ 3 := by rintro rfl; omega
      unfold inK
      omega
    have hypos : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have hyK : inK (y % 15) :=
      divisor_residue (by decide)
        (fun a b ha hb => inK_mul ⟨a, ha⟩ ⟨b, hb⟩)
        (by decide) hypos hy (fun q hq hqm =>
          (inverse hqm.choose_spec).1.resolve_right (fun h => hprimes ⟨q, hq, hqm, h⟩))
    have hdK := inK_mul ⟨x % 15, Nat.mod_lt _ (by decide)⟩
      ⟨y % 15, Nat.mod_lt _ (by decide)⟩ hxK hyK
    have hdmod : (x * y) % 15 = 14 := by omega
    change inK ((x % 15 * (y % 15)) % 15) at hdK
    rw [← Nat.mul_mod, hdmod] at hdK
    exact (by decide : ¬ inK 14) hdK
  · rintro ⟨q, _, hqm, hqmod⟩
    change q ∣ m at hqm
    obtain ⟨e, he⟩ := hqm
    have hem : e ∣ m := he.symm ▸ Nat.dvd_mul_left e q
    have witness (u v : ℕ) (hu : u ∣ 4) (hv : v ∣ m) (hr : (u * v) % 15 = 14) :
        ∃ d : ℕ, 0 < d ∧ d ∣ p + 3 ∧ 15 ∣ d + 1 :=
      ⟨u * v, by omega, hfactor.symm ▸ Nat.mul_dvd_mul hu hv, by omega⟩
    rcases hqmod with h | h | h | h
    · exact witness 2 q (by decide) ⟨e, he⟩ (by rw [Nat.mul_mod, h])
    · exact witness 4 q (by decide) ⟨e, he⟩ (by rw [Nat.mul_mod, h])
    · exact witness 2 e (by decide) hem (by rw [Nat.mul_mod, (inverse he).2 h])
    · exact witness 1 q (by decide) ⟨e, he⟩ (by simpa using h)

theorem add_four_excluded (p : ℕ) (hp : p % 180 = 1)
    (hH2 : ∀ v : ℕ, v ∣ (p + 4) / 5 → v % 4 ≠ 3) :
    ¬ ∃ d : ℕ, 0 < d ∧ d ∣ p + 4 ∧ 20 ∣ d + 1 := by
  have hfactor : p + 4 = 5 * ((p + 4) / 5) := by omega
  rintro ⟨d, _, hdiv, hmod⟩
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp (hfactor ▸ hdiv)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hu with rfl | rfl <;>
    exact hH2 v hv (by omega)

theorem add_five_iff (p : ℕ) (hp : p % 180 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ p + 5 ∧ 25 ∣ d + 1) ↔
      ∃ v : ℕ, v ∣ (p + 5) / 6 ∧
        (v % 25 = 4 ∨ v % 25 = 8 ∨ v % 25 = 12 ∨ v % 25 = 24) := by
  have hfactor : p + 5 = 6 * ((p + 5) / 6) := by omega
  constructor
  · rintro ⟨d, _, hdiv, hmod⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp (hfactor ▸ hdiv)
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (show u ∣ 2 * 3 from hu)
    refine ⟨v, hv, ?_⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime Nat.prime_three).mp hb with rfl | rfl <;>
      omega
  · rintro ⟨v, hv, hr⟩
    have witness (u : ℕ) (hu : u ∣ 6) (h : (u * v) % 25 = 24) :
        ∃ d : ℕ, 0 < d ∧ d ∣ p + 5 ∧ 25 ∣ d + 1 :=
      ⟨u * v, by omega, hfactor.symm ▸ Nat.mul_dvd_mul hu hv, by omega⟩
    rcases hr with h | h | h | h
    · exact witness 6 (by decide) (by rw [Nat.mul_mod, h])
    · exact witness 3 (by decide) (by rw [Nat.mul_mod, h])
    · exact witness 2 (by decide) (by rw [Nat.mul_mod, h])
    · exact witness 1 (by decide) (by simpa using h)

end SierpinskiSmallOffsets

#print axioms SierpinskiSmallOffsets.add_one_iff
#print axioms SierpinskiSmallOffsets.add_two_iff
#print axioms SierpinskiSmallOffsets.divisor_residue
#print axioms SierpinskiSmallOffsets.inK_mul
#print axioms SierpinskiSmallOffsets.inverse_mod_fifteen
#print axioms SierpinskiSmallOffsets.add_three_iff
#print axioms SierpinskiSmallOffsets.add_four_excluded
#print axioms SierpinskiSmallOffsets.add_five_iff
