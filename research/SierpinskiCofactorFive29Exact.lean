import SierpinskiFixedDenominator
import Mathlib.Tactic

/-! Exact failure of the first denominator (p+29)/5 when p+29=150R. -/

namespace SierpinskiCofactorFive29Exact

/-- The possible residues of a divisor of R when the first denominator fails. -/
def Allowed (r x : ℕ) : Prop :=
  (r=1 ∧ x=1) ∨ (r=6 ∧ (x=1 ∨ x=6 ∨ x=21)) ∨ (r=21 ∧ (x=1 ∨ x=21))
  deriving Decidable

private def factors : List ℕ := [1,2,3,4,5,6,9,10,12,15,18,20,25,30,36,45,50,60,75,90,100,150,180,225,300,450,900]

private theorem mem_factors {d : ℕ} (hd : d ∣ 900) : d ∈ factors := by
  have h : ∀ n : Fin 901, n.val ∣ 900 → n.val ∈ factors := by decide +kernel
  exact h ⟨d,by have := Nat.le_of_dvd (by decide : 0<900) hd; omega⟩ hd

private theorem dvd_of_mem {d : ℕ} (hd : d ∈ factors) : d ∣ 900 :=
  (by decide : ∀ n ∈ factors, n ∣ 900) d hd

private def Avoid (r d : ℕ) : Prop := (r+d)%29≠0 ∧ (5*d+1)%29≠0
  deriving Decidable

private def Good (r x : ℕ) : Prop := ∀ c ∈ factors, ∀ i : Fin 3, Avoid r (c*x^i.val)
  deriving Decidable

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem necessary_table : ∀ u v : Fin 29,
    let r := (u.val*v.val)%29
    r≠0 → Good r r → Good r u.val → Good r v.val → Allowed r u.val := by
  decide +kernel

private theorem sufficient_table : ∀ r u v : Fin 29,
    Allowed r.val u.val → Allowed r.val v.val → ∀ c ∈ factors, Avoid r.val (c*u.val*v.val) := by
  decide +kernel

private theorem transport {a b d e : ℕ} (ha : a ≡ b [MOD 29]) (hd : d ≡ e [MOD 29]) :
    Avoid a d ↔ Avoid b e := by
  have h1 := ha.add hd
  have h2 := (hd.mul_left 5).add_right 1
  unfold Avoid Nat.ModEq at *
  rw [h1,h2]

private theorem self_residue (n : ℕ) : n ≡ n%29 [MOD 29] := by simp [Nat.ModEq]

private theorem pivot_residue (R : ℕ) : 30*R ≡ R%29 [MOD 29] := by
  simpa only [one_mul] using (show 30 ≡ 1 [MOD 29] by decide).mul (self_residue R)

/-- Exact classification even when the cofactor Q=(p+4)/25 is composite. -/
theorem miss_iff {p R : ℕ} (hp : p.Prime) (hp29 : p≠29) (he : p+29=150*R) :
    (¬ ∃ y z : ℕ, 0<y ∧ 0<z ∧ 5*(30*R)*y*z=p*((30*R)*y+(30*R)*z+y*z)) ↔
    ∀ v : ℕ, v ∣ R → Allowed (R%29) (v%29) := by
  have hpr : Nat.Prime 29 := by decide
  have hcp : (29:ℕ).Coprime p := (Nat.coprime_primes hpr hp).mpr (Ne.symm hp29)
  have hR : R%29≠0 := by
    intro hz
    have hh := (Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_mul_left R 150)
    rw [← he] at hh
    exact (hpr.coprime_iff_not_dvd.mp hcp) ((Nat.dvd_add_iff_left (dvd_refl 29)).mpr hh)
  have hcm : (29:ℕ).Coprime (30*R) := (by decide : (29:ℕ).Coprime 30).mul_right
    (hpr.coprime_iff_not_dvd.mpr fun h => hR (Nat.mod_eq_zero_of_dvd h))
  have hb : 5*(30*R)=p+29 := by omega
  rw [SierpinskiFixedDenominator.fixed_denominator_iff_offsets hp (by decide : 0<29)
    (by omega : 0<30*R) hcp hcm hb]
  have hiff {d : ℕ} : (¬ (29 ∣ 30*R+d ∨ 29 ∣ 5*d+1)) ↔ Avoid (30*R) d := by
    simp [Avoid,Nat.dvd_iff_mod_eq_zero,not_or]
  constructor
  · intro h v hv
    have good {z : ℕ} (hz : z ∣ R) : Good (R%29) (z%29) := by
      intro c hc i
      apply (transport (pivot_residue R) ((self_residue z |>.pow i.val).mul_left c)).mp
      apply hiff.mp
      intro hh
      apply h
      refine ⟨c*z^i.val,?_,hh⟩
      rw [Nat.mul_pow]
      exact Nat.mul_dvd_mul (dvd_of_mem hc) ((pow_dvd_pow_of_dvd hz i.val).trans
        (pow_dvd_pow R (by have := i.isLt; omega)))
    obtain ⟨w, hw⟩ := hv
    have hw' : w ∣ R := hw ▸ Nat.dvd_mul_left w v
    let u' : Fin 29 := ⟨v%29,Nat.mod_lt _ (by decide)⟩
    let v' : Fin 29 := ⟨w%29,Nat.mod_lt _ (by decide)⟩
    have hr : (u'.val*v'.val)%29=R%29 := by dsimp [u',v']; rw [← Nat.mul_mod,← hw]
    have ht := necessary_table u' v'
    dsimp only at ht
    rw [hr] at ht
    exact ht hR (good (dvd_refl R)) (good (hw ▸ Nat.dvd_mul_right v w)) (good hw')
  · rintro h ⟨d,hd,hit⟩
    rw [Nat.mul_pow,pow_two R] at hd
    obtain ⟨c,b,hc,hb',hcb⟩ := Nat.dvd_mul.mp hd
    obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp hb'
    have hre : d ≡ c*(u%29)*(v%29) [MOD 29] := by
      rw [← hcb,← huv,← Nat.mul_assoc]
      exact ((self_residue u).mul_left c).mul (self_residue v)
    apply hiff.mpr _ hit
    apply (transport (pivot_residue R) hre).mpr
    exact sufficient_table ⟨R%29,Nat.mod_lt _ (by decide)⟩
      ⟨u%29,Nat.mod_lt _ (by decide)⟩ ⟨v%29,Nat.mod_lt _ (by decide)⟩
      (h u hu) (h v hv) c (mem_factors hc)

#print axioms miss_iff

end SierpinskiCofactorFive29Exact
