import SierpinskiPrimeNormalForm

/-! The first branch of the fixed-core divisor test. -/

namespace SierpinskiFixedCoreLinear

open SierpinskiEgyptianFractionConjecture (HasSierpinskiDecomposition)

/-- The divisor `g` also divides the numerator of the second quotient. -/
theorem dvd_p_mul_n_add_b {k n p g : ℕ} (hcore : g ∣ 5 * k * n ^ 2 + 1)
    (hgap : 5 * k * n ∣ p + g) :
    let b := (p + g) / (5 * k * n)
    g ∣ p * n + b := by
  intro b
  have hb : 5 * k * n * b = p + g := Nat.mul_div_cancel' hgap
  have hcop : Nat.Coprime g (5 * k * n) := by
    apply Nat.Coprime.coprime_dvd_left hcore
    rw [show 5 * k * n ^ 2 = (5 * k * n) * n by ring]
    exact (Nat.coprime_mul_left_add_left 1 (5 * k * n) n).mpr (Nat.coprime_one_left _)
  apply hcop.dvd_of_dvd_mul_left
  have heq : (5 * k * n) * (p * n + b) = p * (5 * k * n ^ 2 + 1) + g := by
    calc
      _ = (5 * k * n) * (p * n) + (5 * k * n) * b := by rw [Nat.mul_add]
      _ = _ := by rw [hb]; ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right hcore p) (dvd_refl g)

/-- The first branch gives positive denominators and the displayed square factor of `p * X * Y * Z`.
When `k` is squarefree, it is the squarefree part of this product. -/
theorem explicit_decomposition {k n p g : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hp : 0 < p) (hg : 0 < g) (hcore : g ∣ 5 * k * n ^ 2 + 1)
    (hgap : 5 * k * n ∣ p + g) :
    let b := (p + g) / (5 * k * n)
    let u := (p * n + b) / g
    let X := k * n * b
    let Y := k * b * u
    let Z := k * p * n * u
    0 < X ∧ 0 < Y ∧ 0 < Z ∧
      5 * X * Y * Z = p * (X * Y + X * Z + Y * Z) ∧
      p * X * Y * Z = k * (k * p * n * b * u) ^ 2 := by
  intro b u X Y Z
  have hb : 5 * k * n * b = p + g := Nat.mul_div_cancel' hgap
  have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by positivity) hgap) (by positivity)
  have hd : g ∣ p * n + b := dvd_p_mul_n_add_b hcore hgap
  have hu : g * u = p * n + b := Nat.mul_div_cancel' hd
  have hupos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by positivity) hd) hg
  refine ⟨by dsimp only [X]; positivity, by dsimp only [Y]; positivity,
    by dsimp only [Z]; positivity, ?_, ?_⟩
  · calc
      _ = (k ^ 2 * p * n * b * u) * ((5 * k * n * b) * u) := by
        dsimp only [X, Y, Z]
        ring
      _ = (k ^ 2 * p * n * b * u) * (p * u + (p * n + b)) := by
        rw [hb, Nat.add_mul, hu]
      _ = _ := by
        dsimp only [X, Y, Z]
        ring
  · dsimp only [X, Y, Z]
    ring

/-- The first branch gives an instance of the official rational predicate. -/
theorem hasSierpinskiDecomposition {k n p g : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hp : 0 < p) (hg : 0 < g) (hcore : g ∣ 5 * k * n ^ 2 + 1)
    (hgap : 5 * k * n ∣ p + g) : HasSierpinskiDecomposition p := by
  obtain ⟨hx, hy, hz, heq, _⟩ := explicit_decomposition hk hn hp hg hcore hgap
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).mpr
  refine ⟨_, _, _, hx, hy, hz, ?_⟩
  simpa only [SierpinskiPrimeNormalForm.Decomposition, add_assoc, add_left_comm, add_comm]
    using heq

#print axioms dvd_p_mul_n_add_b
#print axioms explicit_decomposition
#print axioms hasSierpinskiDecomposition

end SierpinskiFixedCoreLinear
