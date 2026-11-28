import Init

/-! A finite subset-product obstruction for divisors in prescribed residue classes. -/

namespace SierpinskiSevenFactors

private def advance (k : Nat) (state : List Nat) (g : Nat) : List Nat :=
  state ++ state.map (fun u => u * g % k)

/-- Search for a path of the given length that stays inside the allowed residues.
The alphabet gives the residues other than 1. Each step adds the subset products
that use the new factor and checks that they stay in the allowed list. -/
def survives (k : Nat) (alphabet : List Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | n + 1, state => alphabet.any fun g =>
      let next := advance k state g
      next.all (1 :: alphabet).contains && survives k alphabet n next

/-- Advance all reachable states by one step. Filtering the allowed list puts
each surviving state in a common order, so equal sets are merged. -/
private def nextFrontier (k : Nat) (alphabet : List Nat) (states : List (List Nat)) :
    List (List Nat) :=
  let allowed := 1 :: alphabet
  (states.flatMap fun state => alphabet.filterMap fun g =>
    let next := advance k state g
    if next.all allowed.contains then some (allowed.filter next.contains) else none).eraseDups

private theorem survives_of_subset {k : Nat} {alphabet small large : List Nat}
    (n : Nat) (hsub : small ⊆ large) (h : survives k alphabet n large = true) :
    survives k alphabet n small = true := by
  induction n generalizing small large with
  | zero => rfl
  | succ n ih =>
    rw [survives] at h ⊢
    obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
    obtain ⟨hallowed, htail⟩ := Bool.and_eq_true_iff.mp h
    have hn : advance k small g ⊆ advance k large g :=
      List.append_subset.mpr
        ⟨hsub.trans (List.subset_append_left _ _),
          (List.map_subset _ hsub).trans (List.subset_append_right _ _)⟩
    exact List.any_eq_true.mpr ⟨g, hg, Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hallowed x (hn hx),
        ih hn htail⟩⟩

/-- A surviving path from a frontier gives a shorter path from the next one. -/
private theorem survives_nextFrontier {k n : Nat} {alphabet state : List Nat}
    {states : List (List Nat)} (hstate : state ∈ states)
    (h : survives k alphabet (n + 1) state = true) :
    ∃ next ∈ nextFrontier k alphabet states, survives k alphabet n next = true := by
  rw [survives] at h
  obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
  obtain ⟨hallowed, htail⟩ := Bool.and_eq_true_iff.mp h
  let next := advance k state g
  refine ⟨(1 :: alphabet).filter next.contains, ?_, survives_of_subset n ?_ htail⟩
  · apply List.mem_eraseDups.mpr
    exact List.mem_flatMap.mpr ⟨state, hstate, List.mem_filterMap.mpr
      ⟨g, hg, if_pos hallowed⟩⟩
  · exact fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2

/-- The frontier after the given number of transitions. -/
def frontier (k : Nat) (alphabet : List Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, states => states
  | n + 1, states => frontier k alphabet n (nextFrontier k alphabet states)

theorem frontier_add (k : Nat) (alphabet : List Nat) (m n : Nat) (states : List (List Nat)) :
    frontier k alphabet (m + n) states = frontier k alphabet n (frontier k alphabet m states) := by
  induction m generalizing states with
  | zero => simp [frontier]
  | succ m ih => simp only [Nat.succ_add, frontier, ih]

/-- An empty frontier certifies that the original subset-product search has no path. -/
theorem no_path_of_empty_frontier {k n : Nat} {alphabet state : List Nat}
    {states : List (List Nat)} (hstate : state ∈ states)
    (hempty : frontier k alphabet n states = []) : survives k alphabet n state = false := by
  induction n generalizing state states with
  | zero =>
    change states = [] at hempty
    simp [hempty] at hstate
  | succ n ih =>
    cases h : survives k alphabet (n + 1) state with
    | false => rfl
    | true =>
      obtain ⟨next, hnext, htail⟩ := survives_nextFrontier hstate h
      rw [ih hnext hempty] at htail
      cases htail

private def Witnessed (k prefixProduct : Nat) (state : List Nat) : Prop :=
  ∀ r ∈ state, ∃ d, d ∣ prefixProduct ∧ d % k = r

private theorem witnessed_advance {k p x : Nat} {state : List Nat}
    (h : Witnessed k p state) : Witnessed k (p * x) (advance k state (x % k)) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨d, hd, hresidue⟩ := h r hr
    exact ⟨d, Nat.dvd_trans hd (Nat.dvd_mul_right p x), hresidue⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨d, hd, hresidue⟩ := h u hu
    exact ⟨d * x, Nat.mul_dvd_mul hd (Nat.dvd_refl x), by rw [Nat.mul_mod, hresidue]⟩

private theorem divisor_or_survives {k Q : Nat} {alphabet : List Nat} (xs : List Nat)
    {p : Nat} {state : List Nat} (hprod : p * xs.prod ∣ Q)
    (hne : ∀ x ∈ xs, x % k ≠ 1) (hstate : Witnessed k p state) :
    (∃ d, d ∣ Q ∧ d % k ∉ 1 :: alphabet) ∨ survives k alphabet xs.length state = true := by
  induction xs generalizing p state with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    have hrest : (p * x) * xs.prod ∣ Q := by
      simpa only [List.prod_cons, Nat.mul_assoc] using hprod
    have hprefix : p * x ∣ Q := Nat.dvd_trans (Nat.dvd_mul_right _ _) hrest
    by_cases hx : x % k ∈ 1 :: alphabet
    · have hg : x % k ∈ alphabet :=
        (List.mem_cons.mp hx).resolve_left (hne x List.mem_cons_self)
      let next := advance k state (x % k)
      have hnext : Witnessed k (p * x) next := witnessed_advance hstate
      cases hcheck : next.all (1 :: alphabet).contains with
      | false =>
        obtain ⟨r, hr, hout⟩ := List.all_eq_false.mp hcheck
        obtain ⟨d, hd, hresidue⟩ := hnext r hr
        exact Or.inl ⟨d, Nat.dvd_trans hd hprefix, fun h =>
          hout (List.contains_iff_mem.mpr (hresidue ▸ h))⟩
      | true =>
        rcases ih hrest (fun y hy => hne y (List.mem_cons_of_mem x hy)) hnext with
          hdivisor | hsurvives
        · exact Or.inl hdivisor
        · exact Or.inr (List.any_eq_true.mpr ⟨x % k, hg, by
            change (next.all (1 :: alphabet).contains && survives k alphabet xs.length next) = true
            rw [hcheck, hsurvives]
            rfl⟩)
    · exact Or.inl ⟨x, Nat.dvd_trans (Nat.dvd_mul_left x p) hprefix, hx⟩

/-- If the subset-product search has no path, some divisor of the quotient has
a residue outside the allowed list. -/
theorem exists_dvd_not_mem_of_no_path {k Q : Nat} {alphabet xs : List Nat} (hk : 1 < k)
    (hprod : xs.prod ∣ Q) (hne : ∀ x ∈ xs, x % k ≠ 1)
    (hstop : survives k alphabet xs.length [1] = false) :
    ∃ d, d ∣ Q ∧ d % k ∉ 1 :: alphabet := by
  have hstart : Witnessed k 1 [1] := by
    intro r hr
    have : r = 1 := List.mem_singleton.mp hr
    subst r
    exact ⟨1, Nat.dvd_refl 1, Nat.mod_eq_of_lt hk⟩
  rcases divisor_or_survives xs (by simpa only [Nat.one_mul] using hprod) hne hstart with
    hdivisor | hsurvives
  · exact hdivisor
  · rw [hstop] at hsurvives
    cases hsurvives

private def residues29 : List Nat :=
  [2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25]

/-- Whether the residue of a natural number belongs to the allowed set modulo 29. -/
def Allowed29 (x : Nat) : Prop :=
  x % 29 ∈ 1 :: residues29

private theorem no_seven_step_path29 : survives 29 residues29 7 [1] = false := by
  exact no_path_of_empty_frontier (states := [[1]]) (by simp) (by decide +kernel)

/-- Seven factors with residues different from 1 force a divisor outside the allowed
residues. A factor of residue 0 is itself such a divisor, so `Q % 29` is unrestricted. -/
theorem exists_dvd_not_allowed29_of_seven_factors {Q : Nat} {xs : List Nat}
    (hlen : xs.length = 7) (hprod : xs.prod ∣ Q)
    (hne : ∀ x ∈ xs, x % 29 ≠ 1) :
    ∃ d, d ∣ Q ∧ ¬ Allowed29 d :=
  exists_dvd_not_mem_of_no_path (by decide) hprod hne (by rw [hlen, no_seven_step_path29])

#print axioms exists_dvd_not_allowed29_of_seven_factors

end SierpinskiSevenFactors
