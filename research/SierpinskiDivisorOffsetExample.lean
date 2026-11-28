import SierpinskiFixedDenominator
import Mathlib.Tactic

namespace SierpinskiDivisorOffsetExample

private def products : List ℕ → List ℕ
  | [] => [1]
  | q :: qs => products qs ++ (products qs).map (q * ·)

private theorem mem_products {qs : List ℕ} (hp : ∀ q ∈ qs, q.Prime)
    {d : ℕ} (hd : d ∣ qs.prod) : d ∈ products qs := by
  induction qs generalizing d with
  | nil => simp [products,Nat.dvd_one.mp (by simpa using hd : d ∣ 1)]
  | cons q qs ih =>
    obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp (show d ∣ q*qs.prod by simpa using hd)
    have hmem := ih (fun n hn => hp n (List.mem_cons_of_mem _ hn)) hb
    rw [products, List.mem_append]
    rcases (Nat.dvd_prime (hp q (by simp))).mp ha with rfl | rfl
    · exact Or.inl (by simpa [← hab] using hmem)
    · exact Or.inr (List.mem_map.mpr ⟨b,hmem,hab⟩)

private theorem misses {p A t : ℕ} {qs : List ℕ} (hp : p.Prime)
    (hqs : ∀ q ∈ qs, q.Prime) (hM : qs.prod=A+t)
    (hb : 5*(A+t)=p+(5*t+4)) (hpos : 0<A+t)
    (hc : (5*t+4).Coprime p) (hcm : (5*t+4).Coprime (A+t))
    (hcalc : ∀ d ∈ products (qs++qs),
      ¬ (5*t+4 ∣ (A+t)+d) ∧ ¬ (5*t+4 ∣ p*(A+t)+d)) :
    ¬ ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*(A+t)*y*z=p*((A+t)*y+(A+t)*z+y*z) := by
  intro h
  have hdiv := (SierpinskiFixedDenominator.fixed_denominator_iff hp (by omega)
    hpos hc hcm hb).mp h
  have hnot {d : ℕ} (hd : d ∣ (A+t)^2) := hcalc d (mem_products
    (fun q hq => hqs q ((List.mem_append.mp hq).elim id id)) (by simpa [List.prod_append,pow_two,hM] using hd))
  rcases hdiv with ⟨d,hd,hh⟩ | ⟨d,hd,hh⟩
  · exact (hnot hd).1 hh
  · exact (hnot hd).2 hh

def p : ℕ := 7239961
def A : ℕ := 1447993

private theorem hp : p.Prime := by unfold p; norm_num1

theorem h2_input : p.Prime ∧ 18001<p ∧ p%278460=1 ∧ (p+4)/5=A ∧
    ¬ A.Prime ∧ ∀ d : ℕ, d ∣ A → d%4=1 := by
  refine ⟨hp,by decide,by decide,by decide,?_,?_⟩
  · intro h
    have hh := (Nat.dvd_prime h).mp (by decide : 281 ∣ A)
    rcases hh with hh | hh <;> revert hh <;> decide
  · intro d hd
    have hm := mem_products (qs:=[281,5153]) (by simp; norm_num) (by exact hd)
    simp [products] at hm
    rcases hm with h | h | h | h <;> subst d <;> decide

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- No divisor of A gives a shift at which the first denominator A+t can be completed. -/
theorem all_divisor_offsets_fail {t : ℕ} (ht : t ∣ A) :
    ¬ ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*(A+t)*y*z=p*((A+t)*y+(A+t)*z+y*z) := by
  have hm := mem_products (qs:=[281,5153]) (by simp; norm_num) (by exact ht)
  simp [products] at hm
  rcases hm with h | h | h | h <;> subst t
  all_goals first
    | exact misses (qs:=[2,723997]) hp (by simp; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact misses (qs:=[2,3,47,5153]) hp (by simp; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact misses (qs:=[2,3,281,859]) hp (by simp; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact misses (qs:=[2,281,5153]) hp (by simp; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The next denominator after A+1 does give a decomposition. -/
theorem successful_offset_two :
    let M := A+2
    let y : ℕ := 4268927164274
    let z : ℕ := 908108308230
    0<M ∧ 0<y ∧ 0<z ∧ 5*M*y*z=p*(M*y+M*z+y*z) := by decide

#print axioms h2_input
#print axioms all_divisor_offsets_fail
#print axioms successful_offset_two

end SierpinskiDivisorOffsetExample
