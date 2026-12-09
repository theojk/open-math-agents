import SierpinskiDualCoreArithmetic

/-! Converse constructions for the two reciprocal affine tests in the Type II normal form. -/

namespace SierpinskiDualCore

/-- The first affine test gives the normal form with `a = n` and `g = h`. -/
theorem parameters_of_affine_first {k n p m f h : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hp : 0 < p) (hm : m = 5 * k * n)
    (hprod : f * h = p + m * n) (hf : m ∣ f + 1) :
    let b := (p + h) / m
    let c := (f + 1) / m
    m ∣ p + h ∧ 0 < b ∧ 0 < c ∧ 5 * k * n * b = p + h ∧ h * c = n + b := by
  intro b c
  have hmpos : 0 < m := by rw [hm]; positivity
  have hc : m * c = f + 1 := Nat.mul_div_cancel' hf
  have hmul : m * (h * c) = m * n + (p + h) := calc
    _ = (m * c) * h := by ring
    _ = (f + 1) * h := by rw [hc]
    _ = p + m * n + h := by rw [Nat.add_mul, hprod, Nat.one_mul]
    _ = _ := by ac_rfl
  have hdvd : m ∣ p + h :=
    (Nat.dvd_add_iff_right (dvd_mul_right m n)).mpr (hmul ▸ dvd_mul_right m (h * c))
  have hb : m * b = p + h := Nat.mul_div_cancel' hdvd
  refine ⟨hdvd, Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hmpos,
    Nat.div_pos (Nat.le_of_dvd (by positivity) hf) hmpos, ?_, ?_⟩
  · simpa only [hm] using hb
  · apply Nat.eq_of_mul_eq_mul_left hmpos
    rw [hmul, Nat.mul_add, hb]

/-- The second affine test gives both exact quotients and the normal form with `c = n`. -/
theorem parameters_of_affine_second {k n p m f h : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hm : m = 5 * k * n)
    (hprod : f * h = m * p * n + 1) (hf : m ∣ f + 1) :
    let a := (f + 1) / m
    let b := (h + 1) / m
    let g := 5 * k * a * b - p
    m ∣ h + 1 ∧ 0 < a ∧ 0 < b ∧ 0 < g ∧
      5 * k * a * b * n = p * n + a + b ∧ 5 * k * a * b = p + g ∧ g * n = a + b := by
  intro a b g
  have hmpos : 0 < m := by rw [hm]; positivity
  have hmul : (f + 1) * h = m * p * n + (h + 1) := calc
    _ = f * h + h := by rw [Nat.add_mul, Nat.one_mul]
    _ = _ := by rw [hprod]; ac_rfl
  have hmpn : m ∣ m * p * n := by
    simpa only [Nat.mul_assoc] using dvd_mul_right m (p * n)
  have hdvd : m ∣ h + 1 :=
    (Nat.dvd_add_iff_right hmpn).mpr (hmul ▸ dvd_mul_of_dvd_left hf h)
  have ha : m * a = f + 1 := Nat.mul_div_cancel' hf
  have hb : m * b = h + 1 := Nat.mul_div_cancel' hdvd
  have hapos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by positivity) hf) hmpos
  have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hmpos
  have hexpand : 5 * k * a * b * n = p * n + a + b := calc
    _ = m * a * b := by rw [hm]; ring
    _ = _ := by
      apply Nat.eq_of_mul_eq_mul_left hmpos
      calc
        _ = (m * a) * (m * b) := by ring
        _ = (f + 1) * (h + 1) := by rw [ha, hb]
        _ = f * h + (f + h + 1) := by ring
        _ = m * (p * n) + (f + 1) + (h + 1) := by rw [hprod]; ring
        _ = _ := by rw [← ha, ← hb]; ring
  have hlt : p < 5 * k * a * b :=
    Nat.lt_of_mul_lt_mul_right (a := n) (by rw [hexpand]; omega)
  have hgpos : 0 < g := Nat.sub_pos_of_lt hlt
  have hgap : 5 * k * a * b = p + g := by
    dsimp only [g]
    omega
  have hsum : g * n = a + b := by
    have hbalance := hexpand
    rw [hgap, Nat.add_mul] at hbalance
    omega
  exact ⟨hdvd, hapos, hbpos, hgpos, hexpand, hgap, hsum⟩

/-- Either affine hit, or the divisibility test with `g = n`, gives positive Type II parameters. -/
theorem parameters_of_paired_hit {k n p : ℕ} (hk : 0 < k) (hn : 0 < n) (hp : 0 < p)
    (hit :
      (∃ f h : ℕ, 0 < f ∧ 0 < h ∧ f * h = p + (5 * k * n) * n ∧ 5 * k * n ∣ f + 1) ∨
      (∃ f h : ℕ, 0 < f ∧ 0 < h ∧ f * h = (5 * k * n) * p * n + 1 ∧ 5 * k * n ∣ f + 1) ∨
      (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 5 * k * a * b = p + n ∧ n ∣ a + b)) :
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      5 * k * a * b = p + g ∧ g * c = a + b := by
  rcases hit with ⟨f, h, _, hh, hprod, hf⟩ | ⟨f, h, _, _, hprod, hf⟩ | ⟨a, b, ha, hb, hgap, hdvd⟩
  · obtain ⟨_, hb, hc, hgap, hsum⟩ := parameters_of_affine_first hk hn hp rfl hprod hf
    exact ⟨n, (p + h) / (5 * k * n), (f + 1) / (5 * k * n), h, hn, hb, hc, hh, hgap, hsum⟩
  · obtain ⟨_, ha, hb, hg, _, hgap, hsum⟩ := parameters_of_affine_second hk hn rfl hprod hf
    let a := (f + 1) / (5 * k * n)
    let b := (h + 1) / (5 * k * n)
    exact ⟨a, b, n, 5 * k * a * b - p, ha, hb, hn, hg, hgap, hsum⟩
  · have hc : 0 < (a + b) / n := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hn
    exact ⟨a, b, (a + b) / n, n, ha, hb, hc, hn, hgap, Nat.mul_div_cancel' hdvd⟩

#print axioms parameters_of_affine_first
#print axioms parameters_of_affine_second
#print axioms parameters_of_paired_hit

end SierpinskiDualCore
