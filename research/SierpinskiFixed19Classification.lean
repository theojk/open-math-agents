import SierpinskiFixed19Residues
import SierpinskiFixedDenominator
import Mathlib.Data.Nat.Factors

/-! The exact gap-19 failure criterion for the literal denominator 4Q. -/

namespace SierpinskiFixed19

private theorem prime19 : Nat.Prime 19 := by decide

private theorem unit_mod {n : Nat} (h : ¬19 ∣ n) : n % 19 ∈ units :=
  mem_units.mpr ⟨Nat.pos_of_ne_zero (fun hz => h (Nat.dvd_of_mod_eq_zero hz)),
    Nat.mod_lt _ (by decide)⟩

private theorem mod_mul (a b : Nat) :
    ((a % 19) * (b % 19)) % 19 = (a * b) % 19 := by
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod]

private theorem mod_mul_three (a b c : Nat) :
    ((a % 19) * (b % 19) * (c % 19)) % 19 = (a * b * c) % 19 := by
  rw [← Nat.mod_mul_mod (a % 19 * (b % 19)) (c % 19) 19, mod_mul a b,
    Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem dvd_four_sq {d : Nat} :
    d ∣ (4 : Nat)^2 ↔ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 := by
  rw [show (4 : Nat)^2 = 2^4 by decide, Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨e, he, rfl⟩
    have hs : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩

/-- The residue support is exactly the square-divisor support of 4 times the
product of the prime list, including when a prime occurs repeatedly. -/
theorem mem_squareResidues_iff {qs : List Nat} (hp : ∀ q ∈ qs, q.Prime)
    (h19 : ¬19 ∣ qs.prod) {r : Nat} :
    r ∈ squareResidues (qs.map (· % 19)) ↔ ∃ d : Nat, d ∣ (4 * qs.prod)^2 ∧ d % 19 = r := by
  induction qs generalizing r with
  | nil =>
    simp only [List.map_nil, squareResidues, List.prod_nil, Nat.mul_one, dvd_four_sq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨8, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨16, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
    · rintro ⟨d, (rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> decide
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self)
    have hrest : ¬19 ∣ qs.prod := fun h => h19 (dvd_mul_of_dvd_right h q)
    have ih' := fun {v : Nat} => ih (fun n hn => hp n (List.mem_cons_of_mem q hn)) hrest (r := v)
    have hsq : (4 * (q :: qs).prod)^2 = q^2 * (4 * qs.prod)^2 := by
      rw [List.prod_cons, Nat.mul_left_comm 4 q qs.prod, Nat.mul_pow]
    rw [List.map_cons, squareResidues, mem_extendDivisors, hsq]
    constructor
    · rintro ⟨_, hr | ⟨v, hv, hr⟩ | ⟨v, hv, hr⟩⟩
      · obtain ⟨b, hb, hmod⟩ := ih'.mp hr
        exact ⟨b, dvd_mul_of_dvd_right hb _, hmod⟩
      · obtain ⟨b, hb, rfl⟩ := ih'.mp hv
        exact ⟨q * b, Nat.mul_dvd_mul (by rw [pow_two]; exact dvd_mul_right q q) hb,
          (mod_mul q b).symm.trans hr⟩
      · obtain ⟨b, hb, rfl⟩ := ih'.mp hv
        exact ⟨q^2 * b, Nat.mul_dvd_mul dvd_rfl hb,
          (by rw [pow_two, ← mod_mul_three]; exact hr)⟩
    · rintro ⟨d, hd, rfl⟩
      have hd19 : ¬19 ∣ d := by
        intro h
        have hn : 19 ∣ 4 * (q :: qs).prod := prime19.dvd_of_dvd_pow (h.trans (hsq.symm ▸ hd))
        exact h19 ((prime19.dvd_mul.mp hn).resolve_left (by decide))
      refine ⟨unit_mod hd19, ?_⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hq).mp ha
      have hs : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      have hmem : b % 19 ∈ squareResidues (qs.map (· % 19)) := ih'.mpr ⟨b, hb, rfl⟩
      rcases hs with rfl | rfl | rfl
      · exact Or.inl (by simpa using hmem)
      · exact Or.inr (Or.inl ⟨b % 19, hmem, by simpa only [pow_one] using mod_mul q b⟩)
      · exact Or.inr (Or.inr ⟨b % 19, hmem, by simpa only [pow_two] using mod_mul_three q q b⟩)

private theorem prod_mod_map (qs : List Nat) : (qs.map (· % 19)).prod % 19 = qs.prod % 19 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← Nat.mul_mod_mod (q % 19) _, ih, mod_mul]

private theorem typeII_mod (x d : Nat) :
    19 ∣ x + d ↔ d % 19 = (19 - x % 19) % 19 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  omega

private theorem typeI_mod (d : Nat) : 19 ∣ 5 * d + 1 ↔ d % 19 = 15 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

/-- The prime residues of Q with each occurrence retained. -/
def factorResidues (Q : Nat) : List Nat := Q.primeFactorsList.map (· % 19)

/-- The two failure families from the gap-19 classification. -/
def FailureCriterion (Q : Nat) : Prop :=
  (positiveBudget (factorResidues Q) ≤ 3 ∧ negativeBudget (factorResidues Q) ≤ 3) ∨
    (Q % 2 = 1 ∧ ∀ q ∈ Q.primeFactorsList, q % 19 = 1 ∨ q % 19 = 7 ∨ q % 19 = 11)

private theorem subgroup_factors_iff {Q : Nat} (hQ : Q ≠ 0) :
    (∀ r ∈ factorResidues Q, inSubgroup r = true) ↔
      (Q % 2 = 1 ∧ ∀ q ∈ Q.primeFactorsList, q % 19 = 1 ∨ q % 19 = 7 ∨ q % 19 = 11) := by
  have hsub (q : Nat) : inSubgroup (q % 19) = true ↔
      q % 19 = 1 ∨ q % 19 = 7 ∨ q % 19 = 11 := by simp [inSubgroup, or_assoc]
  constructor
  · intro h
    have hf (q : Nat) (hq : q ∈ Q.primeFactorsList) :=
      (hsub q).mp (h (q % 19) (List.mem_map.mpr ⟨q, hq, rfl⟩))
    refine ⟨?_, hf⟩
    have hn : ¬2 ∣ Q := by
      intro hd
      have hm := hf 2 ((Nat.mem_primeFactorsList hQ).mpr ⟨Nat.prime_two, hd⟩)
      exact (by decide : ¬(2 % 19 = 1 ∨ 2 % 19 = 7 ∨ 2 % 19 = 11)) hm
    omega
  · rintro ⟨_, hf⟩ r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact (hsub q).mpr (hf q hq)

/-- Both divisor tests at gap 19 fail exactly when the prime factors of Q
satisfy the stated budgets or lie in the order-three subgroup with Q odd. -/
theorem no_divisor_offsets_iff {Q : Nat} (hQ : Q ≠ 0) (h19 : ¬19 ∣ Q) :
    (¬ ∃ d : Nat, d ∣ (4 * Q)^2 ∧ (19 ∣ 4 * Q + d ∨ 19 ∣ 5 * d + 1)) ↔
      FailureCriterion Q := by
  have hprod := Nat.prod_primeFactorsList hQ
  have hlist : ∀ r ∈ factorResidues Q, r ∈ units := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact unit_mod (fun hd => h19 (hd.trans ((Nat.mem_primeFactorsList hQ).mp hq).2))
  have hmem (r : Nat) : r ∈ squareResidues (factorResidues Q) ↔
      ∃ d : Nat, d ∣ (4*Q)^2 ∧ d % 19 = r := by
    simpa only [factorResidues, hprod] using
      (mem_squareResidues_iff (qs := Q.primeFactorsList) (fun _ h => Nat.prime_of_mem_primeFactorsList h)
        (hprod.symm ▸ h19) (r := r))
  have htarget : (4 * (factorResidues Q).prod) % 19 = (4 * Q) % 19 := by
    rw [← Nat.mul_mod_mod 4 _, factorResidues, prod_mod_map, hprod, Nat.mul_mod_mod]
  have hc := both_targets_miss_iff (factorResidues Q) hlist
  rw [htarget, hmem, hmem, subgroup_factors_iff hQ, ← FailureCriterion] at hc
  rw [← hc]
  constructor
  · intro h
    exact ⟨fun ⟨d, hd, h₂⟩ => h ⟨d, hd, Or.inl ((typeII_mod _ _).mpr h₂)⟩,
      fun ⟨d, hd, h₁⟩ => h ⟨d, hd, Or.inr ((typeI_mod _).mpr h₁)⟩⟩
  · rintro ⟨h₂, h₁⟩ ⟨d, hd, ht | ht⟩
    · exact h₂ ⟨d, hd, (typeII_mod _ _).mp ht⟩
    · exact h₁ ⟨d, hd, (typeI_mod _).mp ht⟩

/-- The prescribed first denominator x = 4Q fails to complete a split of 5/p
exactly in the two classified families. -/
theorem fixed_denominator_failure_iff {p : Nat} (hp : p.Prime) (hpmod : p % 278460 = 1) :
    let Q := (p + 19) / 20
    let x := 4 * Q
    (¬ ∃ y z : Nat, 0 < y ∧ 0 < z ∧ 5*x*y*z = p*(x*y + x*z + y*z)) ↔
      FailureCriterion Q := by
  dsimp only
  let Q := (p + 19) / 20
  have hpiv : 5 * (4 * Q) = p + 19 := by dsimp [Q]; omega
  have hQ : Q ≠ 0 := by intro h; simp [h] at hpiv
  have hp19 : ¬19 ∣ p := by
    intro hd
    have he := (Nat.dvd_prime hp).mp hd
    omega
  have hQ19 : ¬19 ∣ Q := by
    intro hd
    have hh : 19 ∣ p + 19 := hpiv ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd 4) 5
    exact hp19 ((Nat.dvd_add_iff_left (dvd_refl 19)).mpr hh)
  have hx19 : Nat.Coprime 19 (4 * Q) :=
    (prime19.coprime_iff_not_dvd.mpr (by decide : ¬19 ∣ 4)).mul_right
      (prime19.coprime_iff_not_dvd.mpr hQ19)
  rw [SierpinskiFixedDenominator.fixed_denominator_iff_offsets hp (by decide)
    (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hQ)) (prime19.coprime_iff_not_dvd.mpr hp19)
    hx19 hpiv]
  exact no_divisor_offsets_iff hQ hQ19

#print axioms mem_squareResidues_iff
#print axioms no_divisor_offsets_iff
#print axioms fixed_denominator_failure_iff

end SierpinskiFixed19
