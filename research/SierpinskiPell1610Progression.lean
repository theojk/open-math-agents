import SierpinskiSquarePellArithmetic
import SierpinskiPrimeNormalForm

/-! A cofactor construction for the surviving index class `t ≡ 1610 (mod 24150)`. -/

namespace SierpinskiPell1610Progression

def p (k : ℕ) : ℕ :=
  1701715964037743253601 + 264809382173995850462556648074093042336506121842695144000 * k

def r (k : ℕ) : ℕ := 3094029025523612989 + 481471603952719728113739360134714622430011130623082080 * k

def s (k : ℕ) : ℕ :=
  21588220310963081218512049539351 +
  6718821946310468238637178881442792310879686045430742687698934885920 * k +
  522768524871160562504800326635702491091221421037076599657504507688392576036230053626471638069748480000 * k ^ 2

def t (k : ℕ) : ℕ := 6111168440845160 + 950978173432435001302006205825228191971938956556400 * k

theorem p_eq (k : ℕ) : p k = 278460 * t k + 1 := by
  unfold p t
  ring

theorem t_residue (k : ℕ) : t k % 24150 = 1610 := by
  rw [t, Nat.add_mod, Nat.mul_mod]
  norm_num

theorem cofactor_identity (k : ℕ) : 550 * r k * s k = p k * (r k + s k) + 110 := by
  unfold p r s
  ring

theorem hasSierpinskiDecomposition (k : ℕ) :
    SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition (p k) := by
  have hp : 0 < p k := by unfold p; positivity
  apply (SierpinskiPrimeNormalForm.hasSierpinskiDecomposition_iff_decomposition hp).2
  exact ⟨p k * r k * s k, 110 * r k, 110 * s k,
    SierpinskiSquareCofactor.denominators_of_cofactor_identity (H := 110) hp (by decide)
      (by unfold r; positivity) (by unfold s; positivity) (cofactor_identity k)⟩

end SierpinskiPell1610Progression
