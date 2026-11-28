import Init

/-! Search for two disjoint products of a list of factors by tracking their residues. -/

namespace SierpinskiSignedDivisors

/-- Assign each occurrence in the list to the left product, the right product, or neither. -/
inductive Assignment : List Nat → Nat → Nat → Prop
  | nil : Assignment [] 1 1
  | unused {x xs r s} : Assignment xs r s → Assignment (x :: xs) r s
  | left {x xs r s} : Assignment xs r s → Assignment (x :: xs) (x * r) s
  | right {x xs r s} : Assignment xs r s → Assignment (x :: xs) r (x * s)

theorem Assignment.mul_dvd_prod {xs : List Nat} {r s : Nat} (h : Assignment xs r s) :
    r * s ∣ xs.prod := by
  induction h with
  | nil => exact Nat.dvd_refl 1
  | unused _ ih => exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)
  | left _ ih =>
    simpa only [List.prod_cons, Nat.mul_assoc] using Nat.mul_dvd_mul_left _ ih
  | @right x xs r s _ ih =>
    rw [List.prod_cons, Nat.mul_left_comm r x s]
    exact Nat.mul_dvd_mul_left x ih

theorem Assignment.append {base xs : List Nat} {r₀ s₀ r s : Nat}
    (hbase : Assignment base r₀ s₀) (h : Assignment xs r s) :
    Assignment (base ++ xs) (r₀ * r) (s₀ * s) := by
  induction hbase with
  | nil => simpa using h
  | unused _ ih => exact .unused ih
  | left _ ih => simpa only [List.cons_append, Nat.mul_assoc] using Assignment.left ih
  | right _ ih => simpa only [List.cons_append, Nat.mul_assoc] using Assignment.right ih

private def advance (k : Nat) (states : List (Nat × Nat)) (x : Nat) : List (Nat × Nat) :=
  (states.flatMap fun (a, b) => [(a, b), (a * x % k, b), (a, b * x % k)]).eraseDups

/-- Start with weighted products. For forced factors, pass their products as `r₀` and
`s₀` and include both in the divisibility budget. -/
def residuePairsFrom (k r₀ s₀ : Nat) (xs : List Nat) : List (Nat × Nat) :=
  xs.foldl (advance k) [(r₀ % k, s₀ % k)]

/-- All reachable pairs, including the assignment leaving every factor unused. -/
def residuePairs (k : Nat) (xs : List Nat) : List (Nat × Nat) :=
  residuePairsFrom k 1 1 xs

private theorem mem_advance_iff {k x : Nat} {states : List (Nat × Nat)} {q : Nat × Nat} :
    q ∈ advance k states x ↔
      ∃ a b, (a, b) ∈ states ∧
        (q = (a, b) ∨ q = (a * x % k, b) ∨ q = (a, b * x % k)) := by
  simp only [advance, List.mem_eraseDups, List.mem_flatMap, Prod.exists, List.mem_cons,
    List.not_mem_nil, or_false]

private theorem mem_fold_iff {k : Nat} {xs : List Nat} {states : List (Nat × Nat)}
    {q : Nat × Nat} (reduced : ∀ a b, (a, b) ∈ states → a % k = a ∧ b % k = b) :
    q ∈ xs.foldl (advance k) states ↔
      ∃ a b r s, (a, b) ∈ states ∧ Assignment xs r s ∧
        q = (a * r % k, b * s % k) := by
  induction xs generalizing states with
  | nil =>
    constructor
    · intro h
      obtain ⟨ha, hb⟩ := reduced q.1 q.2 h
      exact ⟨q.1, q.2, 1, 1, h, .nil, by simp [ha, hb]⟩
    · rintro ⟨a, b, r, s, hab, h, rfl⟩
      obtain ⟨ha, hb⟩ := reduced a b hab
      cases h
      simpa [ha, hb] using hab
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    · constructor
      · rintro ⟨a', b', r, s, hstep, h, rfl⟩
        obtain ⟨a, b, hab, heq⟩ := mem_advance_iff.mp hstep
        rcases heq with heq | heq | heq
        · cases heq
          exact ⟨a', b', r, s, hab, .unused h, rfl⟩
        · cases heq
          exact ⟨a, b', x * r, s, hab, .left h, by simp [Nat.mul_assoc]⟩
        · cases heq
          exact ⟨a', b, r, x * s, hab, .right h, by simp [Nat.mul_assoc]⟩
      · rintro ⟨a, b, r, s, hab, h, rfl⟩
        cases h with
        | unused h => exact ⟨a, b, _, _, mem_advance_iff.mpr ⟨a, b, hab, .inl rfl⟩, h, rfl⟩
        | left h =>
          exact ⟨a * x % k, b, _, _, mem_advance_iff.mpr ⟨a, b, hab, .inr (.inl rfl)⟩,
            h, by simp [Nat.mul_assoc]⟩
        | right h =>
          exact ⟨a, b * x % k, _, _, mem_advance_iff.mpr ⟨a, b, hab, .inr (.inr rfl)⟩,
            h, by simp [Nat.mul_assoc]⟩
    · intro a' b' h
      obtain ⟨a, b, hab, heq⟩ := mem_advance_iff.mp h
      obtain ⟨ha, hb⟩ := reduced a b hab
      rcases heq with heq | heq | heq <;> cases heq <;> simp [ha, hb]

/-- The weighted search represents exactly the residues of the assigned products. -/
theorem mem_residuePairsFrom_iff {k r₀ s₀ : Nat} {xs : List Nat} {q : Nat × Nat} :
    q ∈ residuePairsFrom k r₀ s₀ xs ↔
      ∃ r s, Assignment xs r s ∧ q = (r₀ * r % k, s₀ * s % k) := by
  unfold residuePairsFrom
  rw [mem_fold_iff]
  · constructor
    · rintro ⟨a, b, r, s, hab, h, heq⟩
      simp only [List.mem_singleton] at hab
      cases hab
      exact ⟨r, s, h, by simpa using heq⟩
    · rintro ⟨r, s, h, heq⟩
      exact ⟨r₀ % k, s₀ % k, r, s, by simp, h, by simpa using heq⟩
  · intro a b h
    simp only [List.mem_singleton] at h
    cases h
    simp

/-- Every assignment is represented, and every reachable pair comes from an assignment. -/
theorem mem_residuePairs_iff {k : Nat} {xs : List Nat} {q : Nat × Nat} :
    q ∈ residuePairs k xs ↔ ∃ r s, Assignment xs r s ∧ q = (r % k, s % k) := by
  simp [residuePairs, mem_residuePairsFrom_iff]

/-- Check the signed assignments for every inverse pair with first residue outside
the exceptional list. The factors in `base` are available to either product. -/
def inverseResidueTable (k : Nat) (base badResidues : List Nat) : Bool :=
  (List.finRange k).all fun d =>
    (List.finRange k).all fun e =>
      if (d.val * e.val) % k = 1 ∧ d.val ∉ badResidues then
        (residuePairs k (base ++ [d.val, e.val])).any fun (a, b) => (a + b) % k == 0
      else true

/-- Lift a checked inverse pair to the residue search over the actual factors. -/
theorem residuePair_of_inverseResidueTable {k d e : Nat} {base badResidues : List Nat}
    (hk : 0 < k) (htable : inverseResidueTable k base badResidues = true)
    (hinv : (d * e) % k = 1) (hd : d % k ∉ badResidues) :
    ∃ a b, (a, b) ∈ residuePairs k (base ++ [d, e]) ∧ (a + b) % k = 0 := by
  let u : Fin k := ⟨d % k, Nat.mod_lt d hk⟩
  let v : Fin k := ⟨e % k, Nat.mod_lt e hk⟩
  have huv : (u.val * v.val) % k = 1 ∧ u.val ∉ badResidues :=
    ⟨(Nat.mul_mod d e k).symm.trans hinv, hd⟩
  unfold inverseResidueTable at htable
  have h := List.all_eq_true.mp (List.all_eq_true.mp htable u (List.mem_finRange u))
    v (List.mem_finRange v)
  rw [if_pos huv] at h
  obtain ⟨⟨a, b⟩, hab, hsum⟩ := List.any_eq_true.mp h
  have hmap : residuePairs k (base ++ [u.val, v.val]) = residuePairs k (base ++ [d, e]) := by
    simp [residuePairs, residuePairsFrom, List.foldl_append, advance, u, v]
  exact ⟨a, b, hmap ▸ hab, beq_iff_eq.mp hsum⟩

/-- Fix the choices for a known prefix, then search over the remaining factors.
For example, take the prefix `[2, 2]` with products `4, 1`, or `[7]` with products `7, 1`. -/
theorem mem_residuePairs_append {k r₀ s₀ : Nat} {base xs : List Nat} {q : Nat × Nat}
    (hbase : Assignment base r₀ s₀) (hmem : q ∈ residuePairsFrom k r₀ s₀ xs) :
    q ∈ residuePairs k (base ++ xs) := by
  obtain ⟨r, s, h, rfl⟩ := mem_residuePairsFrom_iff.mp hmem
  exact mem_residuePairs_iff.mpr ⟨r₀ * r, s₀ * s, hbase.append h, rfl⟩

/-- Recover positive products with the certified residues, the required sum divisibility,
and the weighted product budget. Positivity follows from divisibility into positive `M`. -/
theorem lift_residuePairFrom {k M r₀ s₀ a b : Nat} {xs : List Nat}
    (hM : 0 < M) (hprod : (r₀ * s₀) * xs.prod ∣ M)
    (hmem : (a, b) ∈ residuePairsFrom k r₀ s₀ xs) (hsum : (a + b) % k = 0) :
    ∃ r s : Nat, 0 < r ∧ 0 < s ∧ r % k = a ∧ s % k = b ∧ k ∣ r + s ∧ r * s ∣ M := by
  obtain ⟨r, s, h, heq⟩ := mem_residuePairsFrom_iff.mp hmem
  cases heq
  have hd : (r₀ * r) * (s₀ * s) ∣ M := by
    calc
      (r₀ * r) * (s₀ * s) = (r₀ * s₀) * (r * s) := by ac_rfl
      _ ∣ M := Nat.dvd_trans (Nat.mul_dvd_mul_left _ h.mul_dvd_prod) hprod
  have hpos := Nat.pos_of_dvd_of_pos hd hM
  refine ⟨r₀ * r, s₀ * s, Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos,
    rfl, rfl, Nat.dvd_iff_mod_eq_zero.mpr ?_, hd⟩
  simpa only [Nat.add_mod (r₀ * r) (s₀ * s) k] using hsum

theorem lift_residuePair {k M a b : Nat} {xs : List Nat}
    (hM : 0 < M) (hprod : xs.prod ∣ M)
    (hmem : (a, b) ∈ residuePairs k xs) (hsum : (a + b) % k = 0) :
    ∃ r s : Nat, 0 < r ∧ 0 < s ∧ r % k = a ∧ s % k = b ∧ k ∣ r + s ∧ r * s ∣ M :=
  lift_residuePairFrom hM (by simpa using hprod) hmem hsum

-- The normal form from SierpinskiPrimeNormalForm, restated as in SierpinskiFiveCofactor.
abbrev NormalForm (p : Nat) : Prop :=
  ∃ r s k : Nat, 0 < r ∧ 0 < s ∧ 0 < k ∧ k ∣ r + s ∧
    (5 * r * s ∣ p + k ∨ 5 * r * s ∣ p * k + 1)

theorem normalForm_of_residuePairFrom {p k M r₀ s₀ a b : Nat} {xs : List Nat}
    (hk : 0 < k) (hM : 0 < M) (hprod : (r₀ * s₀) * xs.prod ∣ M)
    (hmem : (a, b) ∈ residuePairsFrom k r₀ s₀ xs) (hsum : (a + b) % k = 0)
    (hnum : 5 * M = p + k ∨ 5 * M = p * k + 1) : NormalForm p := by
  obtain ⟨r, s, hr, hs, _, _, hsum', hd⟩ := lift_residuePairFrom hM hprod hmem hsum
  have hscaled : 5 * r * s ∣ 5 * M := by
    simpa only [Nat.mul_assoc] using Nat.mul_dvd_mul_left 5 hd
  refine ⟨r, s, k, hr, hs, hk, hsum', ?_⟩
  rcases hnum with hn | hn
  · exact Or.inl (hn ▸ hscaled)
  · exact Or.inr (hn ▸ hscaled)

theorem normalForm_of_residuePair {p k M a b : Nat} {xs : List Nat}
    (hk : 0 < k) (hM : 0 < M) (hprod : xs.prod ∣ M)
    (hmem : (a, b) ∈ residuePairs k xs) (hsum : (a + b) % k = 0)
    (hnum : 5 * M = p + k ∨ 5 * M = p * k + 1) : NormalForm p :=
  normalForm_of_residuePairFrom hk hM (by simpa using hprod) hmem hsum hnum

end SierpinskiSignedDivisors
