import SierpinskiCofactorFiveProgressions

/-! Eleven polynomial identities cover 52 of the 90 residual index classes
when tested at their common period. -/

namespace SierpinskiCrossModulus

open SierpinskiFiveCofactor (NormalForm)
open SierpinskiCofactorFiveProgressions (Remaining restrictions exceptions)

private abbrev candidate (n : ℕ) := 3341521 + 20884500*n

def exceptions38 : List ℕ := [2577, 21273, 44192, 45009, 46619, 54922, 75599, 78615, 88272, 138964, 148003, 238956, 239773, 244718, 247777, 252446, 257391, 263466, 265694, 302321, 303138, 308083, 333429, 333728, 341732, 346401, 357421, 397093, 429868, 453561, 502847, 505906, 515520, 523823, 525766, 526583, 529599, 539256]

private def Covered (n : ℕ) : Prop :=
  n % 437 = 93 ∨
  n % 989 = 208 ∨
  n % 12673 = 6947 ∨
  n % 667 = 538 ∨
  n % 989 = 814 ∨
  n % 667 = 262 ∨
  n % 989 = 699 ∨
  n % 989 = 423 ∨
  n % 544939 = 171739 ∨
  n % 18791 = 7384 ∨
  n % 544939 = 434813
private instance (n : ℕ) : Decidable (Covered n) := by unfold Covered; infer_instance

local macro "certI " r:term "," s:term "," k:term "," h:term "," w:term : tactic =>
  `(tactic| exact ⟨$r, $s, $k, by positivity, by positivity, by positivity,
    ⟨$h, by ring⟩, Or.inr ⟨$w, by ring⟩⟩)

local macro "certII " r:term "," s:term "," k:term "," h:term "," w:term : tactic =>
  `(tactic| exact ⟨$r, $s, $k, by positivity, by positivity, by positivity,
    ⟨$h, by ring⟩, Or.inl ⟨$w, by ring⟩⟩)

private theorem covered_gives_form (n : ℕ) (hc : Covered n) : NormalForm (candidate n) := by
  unfold Covered at hc
  unfold candidate
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · let t := n / 437
    have hn : n = 93 + 437*t := by dsimp [t]; omega
    rw [hn]
    certI (161), (689959759 + 3236500800*t), (5424), (127205 + 596700*t), (19)
  · let t := n / 989
    have hn : n = 208 + 989*t := by dsimp [t]; omega
    rw [hn]
    certII (23), (86), (109), (1), (439567 + 2088450*t)
  · let t := n / 12673
    have hn : n = 6947 + 12673*t := by dsimp [t]; omega
    rw [hn]
    certI (203), (426852992656 + 778664659500*t), (426852992859 + 778664659500*t), (1), (142943806 + 260757900*t)
  · let t := n / 667
    have hn : n = 538 + 667*t := by dsimp [t]; omega
    rw [hn]
    certII (29), (77511742 + 96068700*t), (69), (1123359 + 1392300*t), (1)
  · let t := n / 989
    have hn : n = 814 + 989*t := by dsimp [t]; omega
    rw [hn]
    certI (23), (86), (109), (1), (187397611 + 227641050*t)
  · let t := n / 667
    have hn : n = 262 + 667*t := by dsimp [t]; omega
    rw [hn]
    certI (18879593 + 48034350*t), (71336985423539 + 362997886576650*t + 461778223725000*t^2), (1229948350054 + 6258585079500*t + 7961693512500*t^2), (58), (1)
  · let t := n / 989
    have hn : n = 699 + 989*t := by dsimp [t]; omega
    rw [hn]
    certII (86), (33957229 + 48034350*t), (1449), (23435 + 33150*t), (1)
  · let t := n / 989
    have hn : n = 423 + 989*t := by dsimp [t]; omega
    rw [hn]
    certI (294582867 + 688492350*t), (2632327274576072 + 12304431083230650*t + 14378818483575000*t^2), (2632327569158939 + 12304431771723000*t + 14378818483575000*t^2), (1), (6)
  · let t := n / 544939
    have hn : n = 171739 + 544939*t := by dsimp [t]; omega
    rw [hn]
    certI (23693), (100941313871 + 320293045800*t), (3334), (30276346 + 96068700*t), (1)
  · let t := n / 18791
    have hn : n = 7384 + 18791*t := by dsimp [t]; omega
    rw [hn]
    certI (1713494339 + 4360451550*t), (267184686335701033 + 1359847951507677450*t + 1730251157523525000*t^2), (14843593780510854 + 75547108659340500*t + 96125064306862500*t^2), (18), (1)
  · let t := n / 544939
    have hn : n = 434813 + 544939*t := by dsimp [t]; omega
    rw [hn]
    certII (1), (23693), (359), (66), (76654332 + 96068700*t)

private def combine (a b c : ℕ) := (298034*a+57362*b+189544*c)%544939

private theorem reconstruct (n : ℕ) : combine (n%1247) (n%19) (n%23) = n%544939 := by
  have h1 := Nat.mod_add_div n 1247
  have h2 := Nat.mod_add_div n 19
  have h3 := Nat.mod_add_div n 23
  let v := 298034*(n%1247)+57362*(n%19)+189544*(n%23)
  have H : v + 544939*(682*(n/1247)+2*(n/19)+8*(n/23)) =
      n + 544939*(1*n) := by dsimp [v]; omega
  change v%544939 = n%544939
  exact (Nat.add_mul_mod_self_left v 544939 (682*(n/1247)+2*(n/19)+8*(n/23))).symm.trans
    ((congrArg (fun k : ℕ => k%544939) H).trans (Nat.add_mul_mod_self_left n 544939 (1*n)))

private theorem table : ∀ a ∈ exceptions, ∀ b ∈ [12,17], ∀ c ∈ [1,9,21],
    Covered (combine a b c) ∨ combine a b c ∈ exceptions38 := by decide

/-- A failure on the cofactor-five progression must lie in one of these
38 classes and must obey the five earlier index exclusions. -/
theorem restrictions38 {n : ℕ} (hp : (3341521+20884500*n).Prime)
    (hn : ¬ NormalForm (3341521+20884500*n)) : Remaining n ∧ n%544939 ∈ exceptions38 := by
  obtain ⟨hR,h19,h23⟩ := restrictions hp hn
  have H := table _ hR.1 _ h19 _ h23
  rw [reconstruct] at H
  refine ⟨hR, H.resolve_left ?_⟩
  intro hc
  apply hn (covered_gives_form n ?_)
  unfold Covered at hc ⊢
  rw [Nat.mod_mod_of_dvd n (by decide : 437 ∣ 544939)] at hc
  rw [Nat.mod_mod_of_dvd n (by decide : 989 ∣ 544939)] at hc
  rw [Nat.mod_mod_of_dvd n (by decide : 12673 ∣ 544939)] at hc
  rw [Nat.mod_mod_of_dvd n (by decide : 667 ∣ 544939)] at hc
  simp only [Nat.mod_mod] at hc
  rw [Nat.mod_mod_of_dvd n (by decide : 18791 ∣ 544939)] at hc
  exact hc

#print axioms restrictions38

end SierpinskiCrossModulus
