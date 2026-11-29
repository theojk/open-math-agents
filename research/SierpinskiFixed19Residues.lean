import Lean.Elab.Tactic.Omega

/-! The gap-19 classification for arbitrary lists of nonzero residues.
The two copies of 2 in the fixed factor 4 are included in the initial state.
Every later occurrence independently contributes exponent 0, 1, or 2. -/

namespace SierpinskiFixed19

/-- The representatives of the units modulo 19. -/
def units : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

theorem mem_units {r : Nat} : r ∈ units ↔ 0 < r ∧ r < 19 := by
  simp [units]
  omega

/-- Base-two logarithm with representative in [-8, 9], indexed by residue. -/
def signedLog (r : Nat) : Int :=
  ([0, 0, 1, -5, 2, -2, -4, 6, 3, 8, -1, -6, -3, 5, 7, -7, 4, -8, 9] : List Int)[r]?.getD 0

theorem signedLog_spec {r : Nat} (hr : r ∈ units) :
    -8 ≤ signedLog r ∧ signedLog r ≤ 9 ∧ 2 ^ (signedLog r + 18).toNat % 19 = r := by
  exact (show ∀ r ∈ units, -8 ≤ signedLog r ∧ signedLog r ≤ 9 ∧
    2 ^ (signedLog r + 18).toNat % 19 = r by decide) r hr

def positiveWeight (r : Nat) : Nat := (signedLog r).toNat

def negativeWeight (r : Nat) : Nat := (-signedLog r).toNat

def positiveBudget (rs : List Nat) : Nat := (rs.map positiveWeight).sum

def negativeBudget (rs : List Nat) : Nat := (rs.map negativeWeight).sum

/-- The order-three subgroup of the units modulo 19. -/
def inSubgroup (r : Nat) : Bool := r == 1 || r == 7 || r == 11

/-- Add the options corresponding to exponents 0, 1 and 2 of one occurrence. -/
def extendDivisors (r : Nat) (ds : List Nat) : List Nat :=
  let candidates := ds ++ ds.map (fun d => (r * d) % 19) ++ ds.map (fun d => (r * r * d) % 19)
  units.filter candidates.contains

theorem mem_extendDivisors {r d : Nat} {ds : List Nat} :
    d ∈ extendDivisors r ds ↔ d ∈ units ∧
      (d ∈ ds ∨ (∃ v ∈ ds, (r * v) % 19 = d) ∨ (∃ v ∈ ds, (r * r * v) % 19 = d)) := by
  simp only [extendDivisors, List.mem_filter, List.contains_iff_mem, List.mem_append,
    List.mem_map]
  exact and_congr_right fun _ => or_assoc

/-- The residues allowed by the exponent choices for 4 times the input factors. -/
def squareResidues : List Nat → List Nat
  | [] => [1, 2, 4, 8, 16]
  | r :: rs => extendDivisors r (squareResidues rs)

private structure State where
  qmod : Nat
  divisors : List Nat
  positive : Nat
  negative : Nat
  subgroup : Bool
  deriving DecidableEq

private def initial : State := ⟨1, squareResidues [], 0, 0, true⟩

private def State.step (s : State) (r : Nat) : State :=
  ⟨r * s.qmod % 19, extendDivisors r s.divisors,
    min 4 (positiveWeight r + s.positive), min 4 (negativeWeight r + s.negative),
    inSubgroup r && s.subgroup⟩

private def State.criterion (s : State) : Bool :=
  (decide (s.positive ≤ 3) && decide (s.negative ≤ 3)) || s.subgroup

private def State.missesI (s : State) : Bool := !s.divisors.contains 15

private def State.missesII (s : State) : Bool :=
  !s.divisors.contains ((19 - (4 * s.qmod) % 19) % 19)

-- All states reachable while Type I is still absent. The two budgets are capped at 4.
private def budgetStates : List State := [
  initial,
  ⟨2, [1,2,4,7,8,13,16], 1, 0, false⟩,
  ⟨4, [1,2,4,7,8,9,13,14,16], 2, 0, false⟩,
  ⟨8, [1,2,4,7,8,9,13,14,16,17,18], 3, 0, false⟩,
  ⟨10, [1,2,4,5,8,10,16], 0, 1, false⟩,
  ⟨1, [1,2,4,5,7,8,10,13,16], 1, 1, false⟩,
  ⟨2, [1,2,4,5,7,8,9,10,13,14,16], 2, 1, false⟩,
  ⟨4, [1,2,4,5,7,8,9,10,13,14,16,17,18], 3, 1, false⟩,
  ⟨5, [1,2,4,5,6,8,10,12,16], 0, 2, false⟩,
  ⟨10, [1,2,4,5,6,7,8,10,12,13,16], 1, 2, false⟩,
  ⟨1, [1,2,4,5,6,7,8,9,10,12,13,14,16], 2, 2, false⟩,
  ⟨2, [1,2,4,5,6,7,8,9,10,12,13,14,16,17,18], 3, 2, false⟩,
  ⟨12, [1,2,3,4,5,6,8,10,11,12,16], 0, 3, false⟩,
  ⟨5, [1,2,3,4,5,6,7,8,10,11,12,13,16], 1, 3, false⟩,
  ⟨10, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16], 2, 3, false⟩,
  ⟨1, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18], 3, 3, false⟩]

private def subgroupStates : List State :=
  [1, 7, 11].flatMap fun r =>
    let ds := [1,2,3,4,5,6,7,8,9,11,12,14,16,17,18]
    [⟨r, ds, 0, 4, true⟩, ⟨r, ds, 4, 0, true⟩, ⟨r, ds, 4, 4, true⟩]

private def certificate : List State := budgetStates ++ subgroupStates

private def State.valid (s : State) : Bool :=
  decide (s ∈ certificate) || (!s.missesI && !s.criterion)

private def State.checked (s : State) : Bool :=
  s.missesI && s.missesII && s.criterion && units.all (fun r => (s.step r).valid)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certificate_checked : certificate.all State.checked = true := by
  decide

private theorem valid_initial : initial.valid = true := by decide

private theorem checked_of_mem {s : State} (h : s ∈ certificate) : s.checked = true :=
  List.all_eq_true.mp certificate_checked s h

private theorem valid_cases {s : State} (h : s.valid = true) :
    s ∈ certificate ∨ (s.missesI = false ∧ s.criterion = false) := by
  simpa only [State.valid, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true'] using h

private theorem valid_step {s : State} {r : Nat} (hs : s.valid = true) (hr : r ∈ units) :
    (s.step r).valid = true := by
  rcases valid_cases hs with hm | ⟨hi, hc⟩
  · have h := checked_of_mem hm
    simp only [State.checked, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.2 r hr
  · have h15 : 15 ∈ s.divisors := by
      simpa [State.missesI, List.contains_iff_mem] using hi
    have h15' : 15 ∈ (s.step r).divisors :=
      mem_extendDivisors.mpr ⟨by decide, Or.inl h15⟩
    have hc' : (s.step r).criterion = false := by
      simp only [State.criterion, Bool.or_eq_false_iff, Bool.and_eq_false_imp,
        decide_eq_true_eq] at hc ⊢
      refine ⟨?_, by simp [State.step, hc.2]⟩
      intro hp
      have hle (a b : Nat) : min 4 (a + b) ≤ 3 → b ≤ 3 := by omega
      exact decide_eq_false (fun hn => of_decide_eq_false (hc.1 (hle _ _ hp)) (hle _ _ hn))
    simp [State.valid, State.missesI, h15', hc']

private def run : List Nat → State
  | [] => initial
  | r :: rs => (run rs).step r

private theorem valid_run (rs : List Nat) (h : ∀ r ∈ rs, r ∈ units) : (run rs).valid = true := by
  induction rs with
  | nil => exact valid_initial
  | cons r rs ih =>
    exact valid_step (ih fun v hv => h v (List.mem_cons_of_mem r hv)) (h r (by simp))

private theorem run_divisors (rs : List Nat) : (run rs).divisors = squareResidues rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [run, State.step, squareResidues, ih]

private theorem run_qmod (rs : List Nat) : (run rs).qmod = rs.prod % 19 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [run, State.step, ih, List.prod_cons]
    rw [Nat.mul_mod_mod]

private theorem min_add_cap (a b : Nat) : min 4 (a + min 4 b) = min 4 (a + b) := by omega

private theorem run_weights (rs : List Nat) :
    (run rs).positive = min 4 (positiveBudget rs) ∧
    (run rs).negative = min 4 (negativeBudget rs) ∧
    (run rs).subgroup = rs.all inSubgroup := by
  induction rs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    simp [run, State.step, positiveBudget, negativeBudget, ih.1, ih.2.1, ih.2.2, min_add_cap]

/-- The two gap-19 targets are absent exactly for the two factor families.
The list may repeat any unit arbitrarily many times, including residue 2. -/
theorem both_targets_miss_iff (rs : List Nat) (h : ∀ r ∈ rs, r ∈ units) :
    ((19 - (4 * rs.prod) % 19) % 19 ∉ squareResidues rs ∧ 15 ∉ squareResidues rs) ↔
      (positiveBudget rs ≤ 3 ∧ negativeBudget rs ≤ 3) ∨
        (∀ r ∈ rs, inSubgroup r = true) := by
  have hc {a : Nat} : min 4 a ≤ 3 ↔ a ≤ 3 := by omega
  have htest : (run rs).criterion = true ↔
      (positiveBudget rs ≤ 3 ∧ negativeBudget rs ≤ 3) ∨
        (∀ r ∈ rs, inSubgroup r = true) := by
    rw [State.criterion, (run_weights rs).1, (run_weights rs).2.1, (run_weights rs).2.2]
    simp [hc, List.all_eq_true]
  have hi : (run rs).missesI = true ↔ 15 ∉ squareResidues rs := by
    simp [State.missesI, run_divisors, List.contains_iff_mem]
  have hii : (run rs).missesII = true ↔
      (19 - (4 * rs.prod) % 19) % 19 ∉ squareResidues rs := by
    simp [State.missesII, run_divisors, run_qmod, Nat.mul_mod_mod, List.contains_iff_mem]
  rw [← hi, ← hii, ← htest]
  rcases valid_cases (valid_run rs h) with hm | ⟨hmi, hmc⟩
  · have ht := checked_of_mem hm
    simp only [State.checked, Bool.and_eq_true] at ht
    simp [ht.1.1.1, ht.1.1.2, ht.1.2]
  · simp [hmi, hmc]

#print axioms both_targets_miss_iff

end SierpinskiFixed19
