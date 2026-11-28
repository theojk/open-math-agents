import SierpinskiFiveCofactor
import Mathlib.Tactic

/-! Variable shifts for the square-head case p = 5x² + 1.
Each factorization qQ = x² + 1 supplies a difference of squares
for every positive shift parameter. -/

namespace SierpinskiQuarticShifts

/-- With t = l+1, the shift is t² ((4t² - 1) C² + 4). -/
def shift (C l : ℕ) := (l+1)^2 * ((2*l+1)*(2*l+3)*C^2+4)

private theorem identity {x q Q C v : ℕ} (head : q*Q=x^2+1)
    (hc : q+Q=2*x+C) (hv : Q=q+v) (l : ℕ) :
    (x+2*C*(l+1)^2)^2 = ((l+1)*v)^2 + (x^2+shift C l) := by
  have hd : v^2+4 = 4*C*x+C^2 := by
    have H := congrArg (fun a : ℕ => a^2) hc
    rw [hv] at H head
    nlinarith only [H,head]
  unfold shift
  have H := congrArg (fun a : ℕ => (l+1)^2*a) hd
  nlinarith only [H]

/-- For any two factors of x² + 1, the test uses divisors of the two
explicit factors of x² + shift. Its denominator gap is 5 * shift - 1. -/
theorem of_factor_pair {x q Q : ℕ} (head : q*Q=x^2+1) (hqQ : q ≤ Q)
    (l : ℕ) :
    let C := q+Q-2*x
    let center := x+2*C*(l+1)^2
    let offset := (l+1)*(Q-q)
    let k := 5*shift C l-1
    (∃ r s : ℕ, r ∣ center-offset ∧ s ∣ center+offset ∧ k ∣ r+s) →
      SierpinskiFiveCofactor.NormalForm (5*x^2+1) := by
  intro C center offset k hx
  obtain ⟨r,s,hr,hs,hk⟩ := hx
  have hv : Q=q+(Q-q) := by omega
  have hsum : 2*x≤q+Q := by
    by_contra! H
    have H' := Nat.pow_le_pow_left (show q+Q+1 ≤ 2*x by omega) 2
    have HH := head
    rw [hv] at H' HH
    nlinarith only [H',HH,Nat.zero_le ((Q-q)^2)]
  have hc : q+Q=2*x+C := by dsimp [C]; omega
  have id : center^2=offset^2+(x^2+shift C l) := identity head hc hv l
  have dpos : 0<shift C l := by unfold shift; positivity
  have hle : offset<center := by
    by_contra! H
    have H' := Nat.pow_le_pow_left H 2
    omega
  have hf : (center-offset)*(center+offset)=x^2+shift C l := by
    have he : center-offset+offset=center := by omega
    have H := id
    rw [← he] at H
    rw [show center+offset=(center-offset)+2*offset by omega]
    nlinarith only [H]
  have hrpos : 0<r := Nat.pos_of_dvd_of_pos hr (by omega)
  have hspos : 0<s := Nat.pos_of_dvd_of_pos hs (by omega)
  have hkpos : 0<k := by dsimp [k]; omega
  refine ⟨r,s,k,hrpos,hspos,hkpos,hk,Or.inl ?_⟩
  have hdvd : r*s ∣ x^2+shift C l := hf ▸ Nat.mul_dvd_mul hr hs
  obtain ⟨w,hw⟩ := hdvd
  refine ⟨w,?_⟩
  have he : k+1=5*shift C l := by dsimp [k]; omega
  nlinarith only [hw,he]

#print axioms of_factor_pair

end SierpinskiQuarticShifts
