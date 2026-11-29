import SierpinskiFiveCofactor

/-! The four Type I identities from `Sierpinski437Extension.md` cover the two
terminal classes of the 37/29 reduction. -/

namespace Sierpinski437Terminal

open SierpinskiFiveCofactor (NormalForm)

private theorem row_mod44 (u : Nat) :
    NormalForm (1 + 121687020 * (1 + 44 * u)) := by
  exact ⟨88, 41345931 + 1819220949 * u, 299, by decide, by omega, by decide,
    ⟨138281 + 6084351 * u, by ring1⟩, Or.inr ⟨2, by ring1⟩⟩

private theorem row_mod24 (u : Nat) :
    NormalForm (1 + 121687020 * (19 + 24 * u)) := by
  exact ⟨1, 10321667 + 13037895 * u, 382284 + 482885 * u,
    by decide, by omega, by omega,
    ⟨27, by ring1⟩, Or.inr ⟨17126323 + 21633248 * u, by ring1⟩⟩

private theorem row_mod1624 (u : Nat) :
    NormalForm (1 + 121687020 * (23 + 1624 * u)) := by
  exact ⟨22736, 457795323954 + 32324330688507 * u, 37188899,
    by decide, by omega, by decide,
    ⟨12310 + 869193 * u, by ring1⟩, Or.inr ⟨2, by ring1⟩⟩

private theorem row_mod516 (u : Nat) :
    NormalForm (1 + 121687020 * (175 + 516 * u)) := by
  exact ⟨3096, 41252186 + 121635017 * u, 2339, by decide, by omega, by decide,
    ⟨17638 + 52003 * u, by ring1⟩, Or.inr ⟨78, by ring1⟩⟩

-- The common period is four times the parent modulus.
private theorem lift_hits (z : Nat) (hz : z < 426324360)
    (h : z % 106581090 = 24120889 ∨ z % 106581090 = 77368699) :
    z % 44 = 1 ∨ z % 24 = 19 ∨ z % 1624 = 23 ∨ z % 516 = 175 := by
  have hsplit := Nat.mod_add_div z 106581090
  have hq : z / 106581090 = 0 ∨ z / 106581090 = 1 ∨
      z / 106581090 = 2 ∨ z / 106581090 = 3 := by omega
  rcases h with h | h <;> rcases hq with hq | hq | hq | hq <;>
    rw [h, hq] at hsplit <;> rw [← hsplit] <;> decide

/-- The terminal congruences give normal forms for arbitrary natural cofactors. -/
theorem normalForm_of_terminal {R : Nat}
    (h : R % 106581090 = 24120889 ∨ R % 106581090 = 77368699) :
    NormalForm (1 + 121687020 * R) := by
  have hlift := lift_hits (R % 426324360) (Nat.mod_lt _ (by decide)) (by
    rwa [Nat.mod_mod_of_dvd R (by decide : 106581090 ∣ 426324360)])
  rw [Nat.mod_mod_of_dvd R (by decide : 44 ∣ 426324360),
    Nat.mod_mod_of_dvd R (by decide : 24 ∣ 426324360),
    Nat.mod_mod_of_dvd R (by decide : 1624 ∣ 426324360),
    Nat.mod_mod_of_dvd R (by decide : 516 ∣ 426324360)] at hlift
  rcases hlift with h44 | h24 | h1624 | h516
  · rw [show R = 1 + 44 * (R / 44) by omega]
    exact row_mod44 (R / 44)
  · rw [show R = 19 + 24 * (R / 24) by omega]
    exact row_mod24 (R / 24)
  · rw [show R = 23 + 1624 * (R / 1624) by omega]
    exact row_mod1624 (R / 1624)
  · rw [show R = 175 + 516 * (R / 516) by omega]
    exact row_mod516 (R / 516)

#print axioms normalForm_of_terminal

end Sierpinski437Terminal
