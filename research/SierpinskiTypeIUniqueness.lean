import SierpinskiTypeINecessity

/-!
# Uniqueness at a fixed Type I shift

For a carrying Type I solution under the large-head hypotheses, the shift
`b = M - a * Q` fixes the smallest denominator `M`. The Type I equations
then fix the other two denominators by cancellation.
-/

namespace SierpinskiTypeIUniqueness

/-- The shift fixes the smallest denominator and gives linear equations for
the other two denominators. -/
theorem denominator_identities {p a Q w r s k h : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (hpA : p + 4 = 5 * (a * Q))
    (hlarge : 200 * a ^ 2 < Q) (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hw : 0 < w) (hr : 0 < r) (hrs : r ≤ s) (hk : 0 < k) (hh : 0 < h)
    (hprod : 5 * w * r * s = p * k + 1) (hsum : r + s = k * h)
    (hcarrier : Q ∣ w * h * r ∨ Q ∣ w * h * s ∨ Q ∣ p * w * r * s) :
    let M := w * h * r
    let Y := w * h * s
    let Z := p * w * r * s
    let b := M - a * Q
    let F := 5 * b + 4
    0 < b ∧ M = a * Q + b ∧ F * Y = p * M + 4 * b ∧ 4 * b * Z = p * M * Y := by
  let M := w * h * r
  let Y := w * h * s
  let Z := p * w * r * s
  let b := M - a * Q
  let F := 5 * b + 4
  change 0 < b ∧ M = a * Q + b ∧ F * Y = p * M + 4 * b ∧ 4 * b * Z = p * M * Y
  obtain ⟨hb, hshift, _⟩ :=
    SierpinskiTypeINecessity.shift_dvd_square hp hQ hpA hlarge hA
      hw hr hrs hk hh hprod hsum hcarrier
  change 0 < b at hb
  change 4 * b = w * h ^ 2 at hshift
  have hM : M = a * Q + b := by
    dsimp only [b] at hb ⊢
    omega
  have hF : p + F = 5 * M := by
    dsimp only [F]
    omega
  refine ⟨hb, hM, ?_, ?_⟩
  · have hbalance : (p + F) * Y = p * Y + (p * M + 4 * b) := calc
      _ = (w * h ^ 2) * (5 * w * r * s) := by rw [hF]; dsimp only [M, Y]; ring
      _ = (w * h) * (p * (k * h) + h) := by rw [hprod]; ring
      _ = _ := by rw [← hsum, hshift]; dsimp only [M, Y]; ring
    rwa [Nat.add_mul, Nat.add_left_cancel_iff] at hbalance
  · rw [hshift]
    dsimp only [M, Y, Z]
    ring

/-- Two carrying Type I parameter families with the same shift give identical
denominators. In particular, each divisor passing the finite test gives a
unique denominator triple among these families. -/
theorem denominators_eq_of_same_shift {p a Q b w₁ r₁ s₁ k₁ h₁ w₂ r₂ s₂ k₂ h₂ : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (hpA : p + 4 = 5 * (a * Q))
    (hlarge : 200 * a ^ 2 < Q) (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hw₁ : 0 < w₁) (hr₁ : 0 < r₁) (hrs₁ : r₁ ≤ s₁) (hk₁ : 0 < k₁) (hh₁ : 0 < h₁)
    (hprod₁ : 5 * w₁ * r₁ * s₁ = p * k₁ + 1) (hsum₁ : r₁ + s₁ = k₁ * h₁)
    (hcarrier₁ : Q ∣ w₁ * h₁ * r₁ ∨ Q ∣ w₁ * h₁ * s₁ ∨ Q ∣ p * w₁ * r₁ * s₁)
    (hb₁ : w₁ * h₁ * r₁ - a * Q = b)
    (hw₂ : 0 < w₂) (hr₂ : 0 < r₂) (hrs₂ : r₂ ≤ s₂) (hk₂ : 0 < k₂) (hh₂ : 0 < h₂)
    (hprod₂ : 5 * w₂ * r₂ * s₂ = p * k₂ + 1) (hsum₂ : r₂ + s₂ = k₂ * h₂)
    (hcarrier₂ : Q ∣ w₂ * h₂ * r₂ ∨ Q ∣ w₂ * h₂ * s₂ ∨ Q ∣ p * w₂ * r₂ * s₂)
    (hb₂ : w₂ * h₂ * r₂ - a * Q = b) :
    w₁ * h₁ * r₁ = w₂ * h₂ * r₂ ∧ w₁ * h₁ * s₁ = w₂ * h₂ * s₂ ∧
      p * w₁ * r₁ * s₁ = p * w₂ * r₂ * s₂ := by
  obtain ⟨hb, hM₁, hY₁, hZ₁⟩ :=
    denominator_identities hp hQ hpA hlarge hA hw₁ hr₁ hrs₁ hk₁ hh₁ hprod₁ hsum₁ hcarrier₁
  obtain ⟨_, hM₂, hY₂, hZ₂⟩ :=
    denominator_identities hp hQ hpA hlarge hA hw₂ hr₂ hrs₂ hk₂ hh₂ hprod₂ hsum₂ hcarrier₂
  simp only [hb₁] at hb hM₁ hY₁ hZ₁
  simp only [hb₂] at hM₂ hY₂ hZ₂
  have hM := hM₁.trans hM₂.symm
  have hY : w₁ * h₁ * s₁ = w₂ * h₂ * s₂ := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 * b + 4 by omega)
    rw [hY₁, hY₂, hM]
  refine ⟨hM, hY, Nat.eq_of_mul_eq_mul_left (show 0 < 4 * b by omega) ?_⟩
  rw [hZ₁, hZ₂, hM, hY]

#print axioms denominator_identities
#print axioms denominators_eq_of_same_shift

end SierpinskiTypeIUniqueness
