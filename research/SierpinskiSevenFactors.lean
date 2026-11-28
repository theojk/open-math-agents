import Init

/-! The finite subset-product obstruction modulo 29 for seven factors. -/

namespace SierpinskiSevenFactors

private def residues : List Nat :=
  [1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25]

/-- Whether the residue of a natural number belongs to the allowed set modulo 29. -/
def Allowed29 (x : Nat) : Prop :=
  x % 29 ∈ residues

private def advance (state : List Nat) (g : Nat) : List Nat :=
  state ++ state.map (fun u => u * g % 29)

/-- Search for a path of the given length that stays inside the allowed residues.
The alphabet excludes 1, and a branch is discarded as soon as a residue leaves the set. -/
private def survives : Nat → List Nat → Bool
  | 0, _ => true
  | n + 1, state => residues.tail.any fun g =>
      let next := advance state g
      next.all residues.contains && survives n next

private theorem no_seven_step_path : survives 7 [1] = false := by decide +kernel

private def Witnessed (prefixProduct : Nat) (state : List Nat) : Prop :=
  ∀ r ∈ state, ∃ d, d ∣ prefixProduct ∧ d % 29 = r

private theorem witnessed_advance {p x : Nat} {state : List Nat}
    (h : Witnessed p state) : Witnessed (p * x) (advance state (x % 29)) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨d, hd, hresidue⟩ := h r hr
    exact ⟨d, Nat.dvd_trans hd (Nat.dvd_mul_right p x), hresidue⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨d, hd, hresidue⟩ := h u hu
    exact ⟨d * x, Nat.mul_dvd_mul hd (Nat.dvd_refl x), by rw [Nat.mul_mod, hresidue]⟩

private theorem divisor_or_survives {Q : Nat} (xs : List Nat) {p : Nat}
    {state : List Nat} (hprod : p * xs.prod ∣ Q)
    (hne : ∀ x ∈ xs, x % 29 ≠ 1) (hstate : Witnessed p state) :
    (∃ d, d ∣ Q ∧ ¬ Allowed29 d) ∨ survives xs.length state = true := by
  induction xs generalizing p state with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    have hrest : (p * x) * xs.prod ∣ Q := by
      simpa only [List.prod_cons, Nat.mul_assoc] using hprod
    have hprefix : p * x ∣ Q := Nat.dvd_trans (Nat.dvd_mul_right _ _) hrest
    by_cases hx : Allowed29 x
    · have hg : x % 29 ∈ residues.tail :=
        (List.mem_cons.mp hx).resolve_left (hne x List.mem_cons_self)
      let next := advance state (x % 29)
      have hnext : Witnessed (p * x) next := witnessed_advance hstate
      cases hcheck : next.all residues.contains with
      | false =>
        obtain ⟨r, hr, hout⟩ := List.all_eq_false.mp hcheck
        obtain ⟨d, hd, hresidue⟩ := hnext r hr
        exact Or.inl ⟨d, Nat.dvd_trans hd hprefix, fun h =>
          hout (List.contains_iff_mem.mpr (hresidue ▸ h))⟩
      | true =>
        rcases ih hrest (fun y hy => hne y (List.mem_cons_of_mem x hy)) hnext with
          hdivisor | hsurvives
        · exact Or.inl hdivisor
        · exact Or.inr (List.any_eq_true.mpr ⟨x % 29, hg, by
            change (next.all residues.contains && survives xs.length next) = true
            rw [hcheck, hsurvives]
            rfl⟩)
    · exact Or.inl ⟨x, Nat.dvd_trans (Nat.dvd_mul_left x p) hprefix, hx⟩

/-- Seven factors with residues different from 1 force a divisor outside the allowed
residues. A factor of residue 0 is itself such a divisor, so (Q \bmod 29) is unrestricted. -/
theorem exists_dvd_not_allowed29_of_seven_factors {Q : Nat} {xs : List Nat}
    (hlen : xs.length = 7) (hprod : xs.prod ∣ Q)
    (hne : ∀ x ∈ xs, x % 29 ≠ 1) :
    ∃ d, d ∣ Q ∧ ¬ Allowed29 d := by
  have hstart : Witnessed 1 [1] := by
    intro r hr
    have : r = 1 := List.mem_singleton.mp hr
    subst r
    exact ⟨1, Nat.dvd_refl 1, rfl⟩
  rcases divisor_or_survives xs (by simpa only [Nat.one_mul] using hprod) hne hstart with
    hdivisor | hsurvives
  · exact hdivisor
  · rw [hlen, no_seven_step_path] at hsurvives
    cases hsurvives

#print axioms exists_dvd_not_allowed29_of_seven_factors

end SierpinskiSevenFactors
