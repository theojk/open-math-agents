import SierpinskiLargeHeadPrime
import SierpinskiNeighborDivisor
import SierpinskiQuadraticDivisor
import SierpinskiTypeIResultant

/-!
# Type I necessity for a large prime in the head

Let `p` and `Q` be prime with `p + 4 = 5 * (a * Q)` and `200 * a ^ 2 < Q`.
Assume the head `a * Q` is neutral, meaning every divisor of it is `1` modulo `4`.
Take positive natural parameters `w`, `r`, `k`, and `h` with `r ≤ s`,
`r + s = k * h`, and `5 * w * r * s = p * k + 1`. The Type I denominators
are `w * h * r`, `w * h * s`, and `p * w * r * s`.

If `Q` divides at least one of these denominators, `structural_necessity`
shows that `Q` avoids the smallest denominator `w * h * r` and divides `s`,
so it divides the other two denominators. There is a positive `j` with
`4 * r = h + j * Q` and `w * h * j = 4 * a`. The theorem `finite_divisor_condition`
shows that `b = w * h * r - a * Q` is positive, `4 * b = w * h ^ 2`, and
`b ∣ a ^ 2` with `5 * b + 4 ∣ a * (5 * a * Q - 8)`.

The proof uses `SierpinskiLargeHeadPrime.split_avoids_prime` and
`SierpinskiTypeIResultant.whj_eq_four_a_of_large_Q_nat`. The converse uses
`SierpinskiNeighborDivisor.square_dvd_iff_nested` to express the shift and
`SierpinskiQuadraticDivisor.typeI_of_quadraticDivisor_at` to construct the parameters.
-/

namespace SierpinskiTypeINecessity

/-- The Type I parameters give a split with `w * h * r` as the smallest
denominator, in the range required by the large-head obstruction. -/
private theorem smallest_denominator {p w r s k h : ℕ}
    (hp : 2 ≤ p) (hw : 0 < w) (hr : 0 < r) (hh : 0 < h)
    (hrs : r ≤ s) (hk : 0 < k) (hsum : r + s = k * h)
    (hprod : 5 * w * r * s = p * k + 1) :
    p < 5 * (w * h * r) ∧ 5 * (w * h * r) ≤ 3 * p ∧
      5 * (w * h * r) * (w * h * s) * (p * w * r * s) =
        p * ((w * h * r) * (w * h * s) + (w * h * r) * (p * w * r * s) +
          (w * h * s) * (p * w * r * s)) ∧
      (5 * (w * h * r) - p) * k = 5 * w * r ^ 2 + 1 := by
  let M := w * h * r
  let y := w * h * s
  let z := p * w * r * s
  change p < 5 * M ∧ 5 * M ≤ 3 * p ∧
    5 * M * y * z = p * (M * y + M * z + y * z) ∧
    (5 * M - p) * k = 5 * w * r ^ 2 + 1
  have hs : 0 < s := hr.trans_le hrs
  have hh_le : h ≤ k * h := by
    simpa using Nat.mul_le_mul_right h (show 1 ≤ k from hk)
  have hps : h ≤ p * s := calc
    h ≤ r + s := hsum ▸ hh_le
    _ ≤ 2 * s := by omega
    _ ≤ p * s := Nat.mul_le_mul_right s hp
  have hMy : M ≤ y := Nat.mul_le_mul_left _ hrs
  have hMz : M ≤ z := calc
    M = (w * r) * h := by dsimp [M]; ring
    _ ≤ (w * r) * (p * s) := Nat.mul_le_mul_left _ hps
    _ = z := by dsimp [z]; ring
  have hsplit : 5 * M * y * z = p * (M * y + M * z + y * z) := calc
    _ = (p * w ^ 2 * h ^ 2 * r * s) * (5 * w * r * s) := by dsimp [M, y, z]; ring
    _ = (p * w ^ 2 * h ^ 2 * r * s) * (p * k + 1) := by rw [hprod]
    _ = (p * w ^ 2 * h * r * s) * (p * (k * h) + h) := by ring
    _ = _ := by rw [← hsum]; dsimp [M, y, z]; ring
  have hupper : 5 * M ≤ 3 * p := by
    refine Nat.le_of_mul_le_mul_right (c := y * z) ?_ (by dsimp [y, z]; positivity)
    rw [← mul_assoc, hsplit]
    calc
      _ ≤ p * (z * y + y * z + y * z) := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_right y hMz) (Nat.mul_le_mul_right z hMy)) _
      _ = (3 * p) * (y * z) := by ring
  have hfk_add : (5 * M) * k = p * k + (5 * w * r ^ 2 + 1) := calc
    _ = (5 * w * r) * (k * h) := by dsimp [M]; ring
    _ = 5 * w * r * s + 5 * w * r ^ 2 := by rw [← hsum]; ring
    _ = _ := by rw [hprod]; ring
  have hlower : p < 5 * M := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    omega
  exact ⟨hlower, hupper, hsplit, by rw [Nat.sub_mul, hfk_add]; omega⟩

/-- If a Type I denominator contains `Q`, the normal-form parameters force
`Q ∣ s` and a positive offset `j` with `4 * r = h + j * Q` and
`w * h * j = 4 * a`. The smallest denominator avoids `Q`. -/
theorem structural_necessity {p a Q w r s k h : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (hpA : p + 4 = 5 * (a * Q))
    (hlarge : 200 * a ^ 2 < Q) (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hw : 0 < w) (hr : 0 < r) (hrs : r ≤ s) (hk : 0 < k) (hh : 0 < h)
    (hprod : 5 * w * r * s = p * k + 1) (hsum : r + s = k * h)
    (hcarrier : Q ∣ w * h * r ∨ Q ∣ w * h * s ∨ Q ∣ p * w * r * s) :
    (¬ Q ∣ w * h * r) ∧ Q ∣ s ∧
      ∃ j : ℕ, 0 < j ∧ 4 * r = h + j * Q ∧ w * h * j = 4 * a := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a * Q by omega)
  have ha_sq : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
  have hQa : Q ≤ a * Q := by simpa using Nat.mul_le_mul_right Q (show 1 ≤ a from ha)
  have hp5 : 5 < p := by omega
  have hQ5 : 5 < Q := by omega
  have hs : 0 < s := hr.trans_le hrs
  obtain ⟨hlo, hhi, hsplit, hfk⟩ :=
    smallest_denominator (by omega) hw hr hh hrs hk hsum hprod
  have hM : ¬ Q ∣ w * h * r :=
    SierpinskiLargeHeadPrime.split_avoids_prime hp hp5 hQ ha hpA (by omega) hA hlo hhi
      (by positivity) (by positivity) hsplit
  have hpQ : ¬ Q ∣ p := by
    intro hd
    have hhead : Q ∣ p + 4 := hpA ▸ dvd_mul_of_dvd_right (dvd_mul_left Q a) 5
    have hfour : Q ∣ 4 := (Nat.dvd_add_iff_right hd).mpr hhead
    have := Nat.le_of_dvd (by decide : 0 < 4) hfour
    omega
  have hsQ : Q ∣ s := by
    simp only [hQ.dvd_mul, not_or] at hM
    rcases hM with ⟨⟨hwQ, hhQ⟩, hrQ⟩
    simpa [hQ.dvd_mul, hpQ, hwQ, hhQ, hrQ] using hcarrier
  have hkQ : Q ∣ 4 * k - 1 := by
    have hleft : Q ∣ 5 * (a * Q) * k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left Q a) 5) k
    have hright : Q ∣ 5 * w * r * s := dvd_mul_of_dvd_right hsQ _
    apply (Nat.dvd_add_iff_left hright).mpr
    rw [show 4 * k - 1 + 5 * w * r * s = 5 * (a * Q) * k by
      have h := congrArg (· * k) hpA
      rw [Nat.add_mul] at h
      omega]
    exact hleft
  let f := 5 * (w * h * r) - p
  have hf : 0 < f := by dsimp [f]; omega
  have hf_eq : f + 5 * (a * Q) = 5 * (w * h * r) + 4 := by dsimp [f]; omega
  have hMbound : w * h * r ≤ 3 * (a * Q) := by omega
  have hhQ : h < Q := by
    by_contra! hbig
    have hwr : w * r ≤ 3 * a := by
      apply Nat.le_of_mul_le_mul_right _ hQ.pos
      calc
        w * r * Q ≤ w * r * h := Nat.mul_le_mul_left _ hbig
        _ = w * h * r := by ring
        _ ≤ 3 * a * Q := by rw [Nat.mul_assoc 3 a Q]; exact hMbound
    have hr_le : r ≤ w * r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ w from hw)
    have hsq : w * r ^ 2 ≤ 9 * a ^ 2 := calc
      w * r ^ 2 = (w * r) * r := by ring
      _ ≤ (3 * a) * (3 * a) := Nat.mul_le_mul hwr (hr_le.trans hwr)
      _ = _ := by ring
    have hk_le : k ≤ f * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ f from hf)
    have hQ_le := Nat.le_of_dvd (by omega : 0 < 4 * k - 1) hkQ
    have hfk_assoc : f * k = 5 * (w * r ^ 2) + 1 := by
      rw [← Nat.mul_assoc 5 w (r ^ 2)]
      exact hfk
    have hk_bound : k ≤ 45 * a ^ 2 + 1 := by omega
    omega
  have hrem : (4 * r) % Q = h := by
    obtain ⟨t, ht⟩ := hsQ
    obtain ⟨l, hl⟩ := hkQ
    have hkl : 4 * k = 1 + Q * l := by omega
    have heq : 4 * r + Q * (4 * t) = h + Q * (l * h) := calc
      _ = 4 * (r + s) := by rw [ht]; ring
      _ = (4 * k) * h := by rw [hsum]; ring
      _ = _ := by rw [hkl]; ring
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhQ] using
      congrArg (· % Q) heq
  let j := (4 * r) / Q
  have hrj : 4 * r = h + j * Q := by
    simpa [j, hrem, Nat.mul_comm Q] using (Nat.mod_add_div (4 * r) Q).symm
  have hj : 0 < j := by
    by_contra hj
    have hhr : 4 * r = h := by simpa [Nat.eq_zero_of_not_pos hj] using hrj
    have hhead : f * (4 * k - 1) = p + 4 := calc
      _ = 4 * (f * k) - f := by rw [Nat.mul_sub]; ring_nf
      _ = 5 * (w * h * r) + 4 - f := by
        rw [hfk, ← hhr]
        congr 1
        ring
      _ = _ := by dsimp [f]; omega
    have hd : 4 * k - 1 ∣ 5 * (a * Q) :=
      hpA ▸ ⟨f, by rw [← hhead, mul_comm]⟩
    obtain ⟨d, e, hd, he, heq⟩ := Nat.dvd_mul.mp hd
    have hd4 : d % 4 = 1 := by
      rcases (Nat.dvd_prime Nat.prime_five).mp hd with rfl | rfl <;> decide
    have he4 := hA e he
    have hmod : (4 * k - 1) % 4 = 1 := by rw [← heq, Nat.mul_mod, hd4, he4]
    omega
  have hwhj : w * h * j ≤ 12 * a := by
    apply Nat.le_of_mul_le_mul_right _ hQ.pos
    calc
      (w * h * j) * Q ≤ (w * h) * (4 * r) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (w * h * r) := by ring
      _ ≤ (12 * a) * Q := by rw [show 12 * a * Q = 4 * (3 * (a * Q)) by ring]; omega
  have hpmod : p % 5 = 1 := by
    have h := congrArg (· % 5) hpA
    rw [Nat.add_mod, Nat.mul_mod] at h
    simp at h
    omega
  have hkmod : k % 5 = 4 := by
    have h := congrArg (· % 5) hprod
    rw [Nat.add_mod, Nat.mul_mod p k, hpmod] at h
    simp [Nat.mul_assoc] at h
    omega
  have hQcop : Q.Coprime 5 :=
    hQ.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hQ5) (Nat.le_of_dvd (by decide) hd))
  refine ⟨hM, hsQ, j, hj, hrj, ?_⟩
  apply SierpinskiTypeIResultant.whj_eq_four_a_of_large_Q_nat ha hw hh hj hf hrj
    _ hfk hkQ hkmod hQcop hwhj hlarge
  simpa only [mul_assoc] using hf_eq

/-- The neutral head forces both `h` and `j` to be even once the offset
equations hold. -/
private theorem offset_factors_even {a Q w h j r : ℕ}
    (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hrj : 4 * r = h + j * Q) (hwhj : w * h * j = 4 * a) :
    2 ∣ h ∧ 2 ∣ j := by
  have hQ4 := hA Q (dvd_mul_left Q a)
  have hsum4 : (h + j) % 4 = 0 := by
    have he : (h + j * Q) % 4 = 0 := by rw [← hrj]; omega
    rw [Nat.add_mod h (j * Q), Nat.mul_mod j Q, hQ4, mul_one, Nat.mod_mod] at he
    rwa [Nat.add_mod h j]
  have odd_factor_mod_four {d : ℕ} (hodd : d % 2 = 1) (hd : d ∣ 4 * a) :
      d % 4 = 1 := by
    have hcop : d.Coprime 4 := by
      have hodd' : Odd d := Nat.odd_iff.mpr hodd
      exact hodd'.coprime_two_right.pow_right 2
    exact hA d ((hcop.dvd_of_dvd_mul_left hd).trans (dvd_mul_right a Q))
  have hh2 : h % 2 = 0 := by
    by_contra hnot
    have hh4 := odd_factor_mod_four (show h % 2 = 1 by omega)
      (hwhj ▸ dvd_mul_of_dvd_left (dvd_mul_left h w) j)
    have hj4 := odd_factor_mod_four (show j % 2 = 1 by omega)
      (hwhj ▸ dvd_mul_left j (w * h))
    omega
  exact ⟨Nat.dvd_of_mod_eq_zero hh2, Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- The smallest denominator of a carrying Type I solution is the head plus
a positive divisor of `a ^ 2` that satisfies the offset divisibility. -/
theorem finite_divisor_condition {p a Q w r s k h : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (hpA : p + 4 = 5 * (a * Q))
    (hlarge : 200 * a ^ 2 < Q) (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hw : 0 < w) (hr : 0 < r) (hrs : r ≤ s) (hk : 0 < k) (hh : 0 < h)
    (hprod : 5 * w * r * s = p * k + 1) (hsum : r + s = k * h)
    (hcarrier : Q ∣ w * h * r ∨ Q ∣ w * h * s ∨ Q ∣ p * w * r * s) :
    let b := w * h * r - a * Q
    0 < b ∧ 4 * b = w * h ^ 2 ∧ b ∣ a ^ 2 ∧ 5 * b + 4 ∣ a * (5 * a * Q - 8) := by
  obtain ⟨_, ⟨t, ht⟩, j, _, hrj, hwhj⟩ :=
    structural_necessity hp hQ hpA hlarge hA hw hr hrs hk hh hprod hsum hcarrier
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := offset_factors_even hA hrj hwhj
  have hu_pos : 0 < u := by omega
  have ha : a = w * u * v := by
    rw [hu, hv] at hwhj
    nlinarith only [hwhj]
  have hM : w * h * r = a * Q + w * u ^ 2 := by
    have he := congrArg ((w * h) * ·) hrj
    rw [hu, hv] at he
    rw [ha, hu]
    nlinarith only [he]
  dsimp only
  rw [hM, Nat.add_sub_cancel_left]
  refine ⟨by positivity, by rw [hu]; ring, ⟨w * v ^ 2, by rw [ha]; ring⟩, ?_⟩
  let f := 5 * (w * u ^ 2) + 4
  change f ∣ a * (5 * a * Q - 8)
  have hf : p + f = 5 * (w * h * r) := by dsimp [f]; omega
  have hfs : f * s = p * r + h := by
    have hbalance : (p + f) * s = p * s + (p * r + h) := calc
      _ = (5 * w * r * s) * h := by rw [hf]; ring
      _ = (p * k + 1) * h := by rw [hprod]
      _ = p * (k * h) + h := by ring
      _ = _ := by rw [← hsum]; ring
    rwa [Nat.add_mul, Nat.add_left_cancel_iff] at hbalance
  have hru : 2 * r = u + v * Q := by rw [hu, hv] at hrj; nlinarith only [hrj]
  have hft : f * (2 * t) = p * v + 5 * a * u := by
    apply Nat.eq_of_mul_eq_mul_left hQ.pos
    calc
      _ = 2 * (f * s) := by rw [ht]; ring
      _ = p * (2 * r) + 2 * h := by rw [hfs]; ring
      _ = Q * (p * v) + (p + 4) * u := by rw [hru, hu]; ring
      _ = _ := by rw [hpA]; ring
  have hscaled : f * (w * u * (2 * t)) = a * p + 5 * a * (w * u ^ 2) := calc
    _ = w * u * (f * (2 * t)) := by ring
    _ = _ := by rw [hft, ha]; ring
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a * Q by omega)
  have hQa : Q ≤ a * Q := by simpa using Nat.mul_le_mul_right Q (show 1 ≤ a from ha_pos)
  have ha_sq : 0 < a ^ 2 := pow_pos ha_pos 2
  have hpn : 5 * a * Q - 8 + 4 = p := by rw [mul_assoc]; omega
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right f a)).mpr
  refine ⟨w * u * (2 * t), ?_⟩
  calc
    _ = a * (5 * a * Q - 8 + 4) + 5 * a * (w * u ^ 2) := by dsimp [f]; ring
    _ = _ := by rw [hpn, hscaled]

/-- The shift of the smallest denominator is positive and divides `a ^ 2`. -/
theorem shift_dvd_square {p a Q w r s k h : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (hpA : p + 4 = 5 * (a * Q))
    (hlarge : 200 * a ^ 2 < Q) (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hw : 0 < w) (hr : 0 < r) (hrs : r ≤ s) (hk : 0 < k) (hh : 0 < h)
    (hprod : 5 * w * r * s = p * k + 1) (hsum : r + s = k * h)
    (hcarrier : Q ∣ w * h * r ∨ Q ∣ w * h * s ∨ Q ∣ p * w * r * s) :
    let b := w * h * r - a * Q
    0 < b ∧ 4 * b = w * h ^ 2 ∧ b ∣ a ^ 2 := by
  obtain ⟨hb, hshift, hdvd, _⟩ :=
    finite_divisor_condition hp hQ hpA hlarge hA hw hr hrs hk hh hprod hsum hcarrier
  exact ⟨hb, hshift, hdvd⟩

/-- A divisor passing the finite test constructs ordered Type I parameters
with smallest denominator `a * Q + b` and with `Q ∣ s`. -/
theorem typeI_of_finite_divisor {p a Q b : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (hpA : p + 4 = 5 * (a * Q))
    (hlarge : 200 * a ^ 2 < Q) (hA : ∀ d : ℕ, d ∣ a * Q → d % 4 = 1)
    (hb : 0 < b) (hbd : b ∣ a ^ 2) (hdiv : 5 * b + 4 ∣ a * (5 * a * Q - 8)) :
    ∃ w h r s k : ℕ, 0 < w ∧ 0 < h ∧ 0 < r ∧ 0 < k ∧ r ≤ s ∧
      5 * w * r * s = p * k + 1 ∧ r + s = k * h ∧ w * h * r = a * Q + b ∧ Q ∣ s := by
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a * Q by omega)
  have ha_sq : 0 < a ^ 2 := pow_pos ha_pos 2
  have hQa : Q ≤ a * Q := by simpa using Nat.mul_le_mul_right Q (show 1 ≤ a from ha_pos)
  have hb_le := Nat.le_of_dvd ha_sq hbd
  let f := 5 * b + 4
  have hf : 0 < f := by dsimp [f]; omega
  have hfQ : f < Q := by dsimp [f]; omega
  have hfp : f < p := by omega
  have hpn : 5 * a * Q - 8 + 4 = p := by rw [mul_assoc]; omega
  obtain ⟨L, u, ⟨v, ha⟩, ⟨w, hL⟩, hb_eq⟩ :=
    SierpinskiNeighborDivisor.square_dvd_iff_nested.mp hbd
  have haw : a = w * u * v := by rw [ha, hL]; ring
  have hbw : b = w * u ^ 2 := by rw [hb_eq, hL]; ring
  have hbu : 0 < w * u ^ 2 := hbw ▸ hb
  have hw : 0 < w := Nat.pos_of_mul_pos_right hbu
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hbu)
  have hu4 := hA u ⟨w * v * Q, by rw [haw]; ring⟩
  have hv4 := hA v ⟨w * u * Q, by rw [haw]; ring⟩
  have hQ4 := hA Q (dvd_mul_left Q a)
  have hparity : (u + v * Q) % 2 = 0 := by
    rw [Nat.add_mod u, Nat.mul_mod v Q, show u % 2 = 1 by omega,
      show v % 2 = 1 by omega, show Q % 2 = 1 by omega]
  obtain ⟨r, hru⟩ := Nat.dvd_of_mod_eq_zero hparity
  have hr : 0 < r := by omega
  let h := 2 * u
  have hh : 0 < h := by dsimp [h]; omega
  have hM : w * h * r = a * Q + b := calc
    _ = (w * u) * (2 * r) := by dsimp [h]; ring
    _ = _ := by rw [← hru, haw, hbw]; ring
  have hrEq : 5 * w * h * r = p + f := calc
    _ = 5 * (w * h * r) := by ring
    _ = _ := by rw [hM]; dsimp [f]; omega
  have hcop : f.Coprime (5 * w * h) := by
    have hcp : f.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hfp) (Nat.le_of_dvd hf hd))).symm
    have hc : f.Coprime (5 * w * h * r) := by rw [hrEq, Nat.coprime_add_self_right]; exact hcp
    exact hc.coprime_dvd_right (dvd_mul_right _ r)
  have hquad : f ∣ p ^ 2 + 5 * w * h ^ 2 := by
    have he : p ^ 2 + 5 * w * h ^ 2 = (5 * Q) * (a * (5 * a * Q - 8)) + 4 * f := calc
      _ = p ^ 2 + 20 * b := by rw [hbw]; dsimp [h]; ring
      _ = (p + 4) * (5 * a * Q - 8) + 4 * f := by rw [← hpn]; dsimp [f]; ring
      _ = _ := by rw [hpA]; ring
    rw [he]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_left f 4)
  obtain ⟨s, k, _, hk, hsEq, hsum, hprod⟩ :=
    SierpinskiQuadraticDivisor.typeI_of_quadraticDivisor_at hh hf hrEq hquad hcop
  have hrs : r ≤ s := by
    apply Nat.le_of_mul_le_mul_left (c := f) ?_ hf
    rw [hsEq]
    exact (Nat.mul_le_mul_right r hfp.le).trans (Nat.le_add_right _ _)
  have hsQ : Q ∣ s := by
    have hmul : Q ∣ 2 * f * s := by
      refine ⟨p * v + 5 * a * u, ?_⟩
      calc
        _ = 2 * (f * s) := by ring
        _ = p * (2 * r) + 2 * h := by rw [hsEq]; ring
        _ = Q * (p * v) + (p + 4) * u := by rw [← hru]; dsimp [h]; ring
        _ = _ := by rw [hpA]; ring
    have hnot : ¬ Q ∣ 2 * f := by
      rw [hQ.dvd_mul, not_or]
      exact ⟨fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega,
        fun hd => (not_le_of_gt hfQ) (Nat.le_of_dvd hf hd)⟩
    exact (hQ.dvd_mul.mp hmul).resolve_left hnot
  refine ⟨w, h, r, s, k, hw, hh, hr, hk, hrs, ?_, hsum, hM, hsQ⟩
  rwa [show 5 * w * r * s = 5 * r * s * w by ring]

#print axioms structural_necessity
#print axioms finite_divisor_condition
#print axioms shift_dvd_square
#print axioms typeI_of_finite_divisor

end SierpinskiTypeINecessity
