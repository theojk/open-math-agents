import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

/-! A divisor of `h*p+r` gives both normal-form alternatives when `5*r*h ∣ p-1`. -/

namespace SierpinskiDivisorSwap

/-- The offset and multiplier in the Type II identity with given r and h. -/
def TypeII (p r h s w : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ r + s = k * h ∧ 5 * w * r * s = p + k

/-- The Type I identity uses the same s and interchanges r and h. -/
def TypeI (p r h s w : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ r + s = k * h ∧ 5 * w * r * s = p * k + 1

private theorem extract_multiple {a b u v : ℕ} (ha : 0 < a)
    (eqn : a * b = a * u + v) : ∃ j, v = a * j ∧ b = u + j := by
  have hub : u ≤ b := Nat.le_of_mul_le_mul_left (show a * u ≤ a * b by omega) ha
  have he := congrArg (a * ·) (show b = u + (b - u) by omega)
  rw [Nat.mul_add] at he
  exact ⟨b - u, by omega, by omega⟩

private theorem balance_iff_typeII {p r h s w : ℕ} (hr : 0 < r) (hh : 0 < h) :
    h * (5 * w * r * s) = h * p + (r + s) ↔ TypeII p r h s w := by
  constructor
  · intro hb
    obtain ⟨k, hsum, heq⟩ := extract_multiple hh hb
    have hk : 0 < k := by
      by_contra! hz
      simp [show k = 0 by omega] at hsum
      omega
    exact ⟨k, hk, hsum.trans (Nat.mul_comm h k), heq⟩
  · rintro ⟨k, _, hsum, heq⟩
    rw [heq, hsum]
    ring1

/-- On this progression the swap fixes s and adds exactly t to the multiplier. -/
theorem swap_iff {p r h s w t : ℕ} (hr : 0 < r) (hh : 0 < h)
    (hp : p = 1 + 5 * r * h * t) :
    TypeII p r h s w ↔ TypeI p h r s (w + t) := by
  rw [← balance_iff_typeII hr hh]
  have convert :
      h * (5 * w * r * s) + 5 * r * h * t * s = r * (5 * (w + t) * h * s) := by ring1
  have shift : (h * p + (r + s)) + 5 * r * h * t * s = p * (h + s) + r := by
    rw [hp]
    ring1
  constructor
  · intro hb
    have he : r * (5 * (w + t) * h * s) = p * (h + s) + r := by
      rw [← convert, hb, shift]
    have he' : r * (5 * (w + t) * h * s) = r * (5 * h * t * (h + s) + 1) + (h + s) := by
      rw [he, hp]
      ring1
    obtain ⟨j, hj, _⟩ := extract_multiple hr he'
    have hjpos : 0 < j := by
      by_contra! hz
      simp [show j = 0 by omega] at hj
      omega
    refine ⟨j, hjpos, hj.trans (Nat.mul_comm r j), Nat.eq_of_mul_eq_mul_left hr ?_⟩
    rw [he, hj]
    ring1
  · rintro ⟨j, _, hj, he⟩
    have he' : r * (5 * (w + t) * h * s) = p * (h + s) + r := by
      rw [he, hj]
      ring1
    omega

/-- A divisor test for fixed r and h, allowing the multiplier and s to vary. -/
theorem exists_typeII_iff_divisor {p r h : ℕ} (hr : 0 < r) (hh : 0 < h) :
    (∃ s w : ℕ, 0 < s ∧ 0 < w ∧ TypeII p r h s w) ↔
    ∃ d : ℕ, 0 < d ∧ d ∣ h * p + r ∧ 5 * r * h ∣ d + 1 := by
  constructor
  · rintro ⟨s, w, hs, hw, hII⟩
    have hb := (balance_iff_typeII hr hh).mpr hII
    have hm : 5 ≤ 5 * (r * (h * w)) :=
      Nat.mul_le_mul_left 5 (Nat.mul_pos hr (Nat.mul_pos hh hw))
    let d := 5 * (r * (h * w)) - 1
    have hplus : d + 1 = 5 * (r * (h * w)) := by dsimp [d]; omega
    have he : d * s + s = h * p + (r + s) := by
      calc
        d * s + s = (d + 1) * s := by ring1
        _ = h * (5 * w * r * s) := by rw [hplus]; ring1
        _ = _ := hb
    exact ⟨d, by omega, ⟨s, by omega⟩, ⟨w, by rw [hplus]; ring1⟩⟩
  · rintro ⟨d, _, ⟨s, hs⟩, ⟨w, hw⟩⟩
    have hspos : 0 < s := by
      by_contra! hz
      simp [show s = 0 by omega] at hs
      omega
    have hwpos : 0 < w := by
      by_contra! hz
      simp [show w = 0 by omega] at hw
    refine ⟨s, w, hspos, hwpos, (balance_iff_typeII hr hh).mp ?_⟩
    calc
      h * (5 * w * r * s) = (5 * r * h * w) * s := by ring1
      _ = d * s + s := by rw [← hw]; ring1
      _ = h * p + (r + s) := by omega

/-- Every positive swapped Type I solution has multiplier strictly larger than t.
Consequently the shift in `swap_iff` can also be inverted on unrestricted witnesses. -/
theorem swapped_multiplier_gt {p r h s v t : ℕ} (hr : 0 < r)
    (hp : p = 1 + 5 * r * h * t) (hi : TypeI p h r s v) : t < v := by
  obtain ⟨j, _, hsum, he⟩ := hi
  have hb : (5 * r * h * v) * s = p * s + (p * h + r) := by
    calc
      _ = r * (5 * v * h * s) := by ring1
      _ = p * (j * r) + r := by rw [he]; ring1
      _ = _ := by rw [← hsum]; ring1
  have hps : p * s = s + (5 * r * h * t) * s := by rw [hp]; ring1
  by_contra! hle
  have bound := Nat.mul_le_mul_right s (Nat.mul_le_mul_left (5 * r * h) hle)
  omega

/-- Either choice of type has the same complete divisor test on this progression. -/
theorem exists_typeI_iff_divisor {p r h t : ℕ} (hr : 0 < r) (hh : 0 < h)
    (hp : p = 1 + 5 * r * h * t) :
    (∃ s v : ℕ, 0 < s ∧ 0 < v ∧ TypeI p h r s v) ↔
    ∃ d : ℕ, 0 < d ∧ d ∣ h * p + r ∧ 5 * r * h ∣ d + 1 := by
  rw [← exists_typeII_iff_divisor hr hh]
  constructor
  · rintro ⟨s, v, hs, _, hi⟩
    have hv := swapped_multiplier_gt hr hp hi
    exact ⟨s, v - t, hs, by omega, (swap_iff hr hh hp).mpr (by
      rwa [show v - t + t = v by omega])⟩
  · rintro ⟨s, w, hs, hw, hII⟩
    exact ⟨s, w + t, hs, by omega, (swap_iff hr hh hp).mp hII⟩

#print axioms exists_typeI_iff_divisor
#print axioms swap_iff
#print axioms exists_typeII_iff_divisor

end SierpinskiDivisorSwap
