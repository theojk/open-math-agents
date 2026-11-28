import SierpinskiFiveCofactor
import Mathlib.Tactic

/-! Egyptian fractions for the full residual progression `p = 1+278460*t`
whenever `t` is prime or is coprime to `43890`. -/

namespace SierpinskiPrimeIndexCover

open SierpinskiFiveCofactor (NormalForm)

private def Hit (rows : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∃ a ∈ rows, n % a.1 = a.2

private instance (rows : List (ℕ × ℕ)) (n : ℕ) : Decidable (Hit rows n) := by
  unfold Hit
  infer_instance

local macro "certII " r:term "," s:term "," k:term "," h:term "," w:term : tactic =>
  `(tactic| exact ⟨$r, $s, $k, by positivity, by positivity, by positivity,
    ⟨$h, by ring⟩, Or.inl ⟨$w, by ring⟩⟩)
local macro "certI " r:term "," s:term "," k:term "," h:term "," w:term : tactic =>
  `(tactic| exact ⟨$r, $s, $k, by positivity, by positivity, by positivity,
    ⟨$h, by ring⟩, Or.inr ⟨$w, by ring⟩⟩)

private theorem stage {n m q : ℕ} {prev next : List ℕ} {rows : List (ℕ × ℕ)}
    (hm : 0<m) (hq : 0<q) (hprev : n%m ∈ prev) (hu : n%q≠0)
    (hpu : (1+278460*n)%q≠0)
    (hperiod : ∀ row ∈ rows, row.1 ∣ m*q)
    (table : ∀ a ∈ prev, ∀ i : Fin q, let z := a+m*i.val;
      z%q≠0 → (1+278460*z)%q≠0 → Hit rows z ∨ z∈next) :
    Hit rows n ∨ n%(m*q)∈next := by
  let z := n%(m*q)
  have hz : z<m*q := Nat.mod_lt _ (Nat.mul_pos hm hq)
  have hquot : z/m<q := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hz)
  have hr := Nat.mod_add_div z m
  change (n%(m*q))%m + m*(z/m)=z at hr
  rw [Nat.mod_mod_of_dvd n (dvd_mul_right m q)] at hr
  have H := table _ hprev ⟨z/m,hquot⟩
  dsimp only at H
  rw [hr] at H
  have Hq : z ≡ n [MOD q] := (Nat.mod_modEq n (m*q)).of_dvd (dvd_mul_left q m)
  have Hp : 1+278460*z ≡ 1+278460*n [MOD q] := (Hq.mul_left 278460).add_left 1
  rcases H (fun h => hu (Eq.trans (Eq.symm Hq) h)) (fun h => hpu (Eq.trans (Eq.symm Hp) h)) with ⟨row,hrow,hh⟩ | hh
  · left
    refine ⟨row,hrow,?_⟩
    dsimp only [z] at hh
    rwa [Nat.mod_mod_of_dvd n (hperiod _ hrow)] at hh
  · exact Or.inr hh

private def rows30 : List (ℕ × ℕ) := [(5,1), (15,7), (15,2), (5,4)]

private theorem solve30 {n : ℕ} (hn : Hit rows30 n) : NormalForm (1+278460*n) := by
  simp [Hit,rows30] at hn
  rcases hn with h0 | h1 | h2 | h3
  · let t := n/5
    have he : n=1+5*t := by dsimp [t]; omega
    rw [he]
    certI (5), (100246 + 501228*t), (9), (11139 + 55692*t), (1)
  · let t := n/15
    have he : n=7+15*t := by dsimp [t]; omega
    rw [he]
    certII (5), (77971 + 167076*t), (54), (1444 + 3094*t), (1)
  · let t := n/15
    have he : n=2+15*t := by dsimp [t]; omega
    rw [he]
    certI (22279 + 167076*t), (229771166 + 3446394224*t + 12923328600*t^2), (45958689 + 689312260*t + 2584665720*t^2), (5), (1)
  · let t := n/5
    have he : n=4+5*t := by dsimp [t]; omega
    rw [he]
    certI (5), (623751 + 779688*t), (14), (44554 + 55692*t), (1)

private def rows210 : List (ℕ × ℕ) := [(35,23), (14,1), (35,18), (7,3), (7,5)]

private theorem solve210 {n : ℕ} (hn : Hit rows210 n) : NormalForm (1+278460*n) := by
  simp [Hit,rows210] at hn
  rcases hn with h0 | h1 | h2 | h3 | h4
  · let t := n/35
    have he : n=23+35*t := by dsimp [t]; omega
    rw [he]
    certI (256195 + 389844*t), (5581025950 + 16985338656*t + 12923328600*t^2), (1116256429 + 3397145700*t + 2584665720*t^2), (5), (1)
  · let t := n/14
    have he : n=1+14*t := by dsimp [t]; omega
    rw [he]
    certII (7), (1137 + 15912*t), (104), (11 + 153*t), (7)
  · let t := n/35
    have he : n=18+35*t := by dsimp [t]; omega
    rw [he]
    certII (5), (200503 + 389844*t), (294), (682 + 1326*t), (1)
  · let t := n/7
    have he : n=3+7*t := by dsimp [t]; omega
    rw [he]
    certII (2), (83543 + 194922*t), (49), (1705 + 3978*t), (1)
  · let t := n/7
    have he : n=5+7*t := by dsimp [t]; omega
    rw [he]
    certI (139235 + 194922*t), (3956265913 + 11077341678*t + 7753997160*t^2), (1978202574 + 5538768300*t + 3876998580*t^2), (2), (1)

private def rows2310 : List (ℕ × ℕ) := [(55,13), (22,17), (11,3), (55,18), (22,15), (77,27), (11,10), (33,19), (11,1)]

private theorem solve2310 {n : ℕ} (hn : Hit rows2310 n) : NormalForm (1+278460*n) := by
  simp [Hit,rows2310] at hn
  rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · let t := n/55
    have he : n=13+55*t := by dsimp [t]; omega
    rw [he]
    certII (1), (48267 + 204204*t), (44), (1097 + 4641*t), (15)
  · let t := n/22
    have he : n=17+22*t := by dsimp [t]; omega
    rw [he]
    certI (8), (11), (19), (1), (204415 + 264537*t)
  · let t := n/11
    have he : n=3+11*t := by dsimp [t]; omega
    rw [he]
    certII (4), (41774 + 153153*t), (99), (422 + 1547*t), (1)
  · let t := n/55
    have he : n=18+55*t := by dsimp [t]; omega
    rw [he]
    certII (5), (66831 + 204204*t), (44), (1519 + 4641*t), (3)
  · let t := n/22
    have he : n=15+22*t := by dsimp [t]; omega
    rw [he]
    certII (8), (11), (19), (1), (9493 + 13923*t)
  · let t := n/77
    have he : n=27+77*t := by dsimp [t]; omega
    rw [he]
    certII (3), (250632 + 714714*t), (539), (465 + 1326*t), (2)
  · let t := n/11
    have he : n=10+11*t := by dsimp [t]; omega
    rw [he]
    certI (22), (227831 + 250614*t), (9), (25317 + 27846*t), (1)
  · let t := n/33
    have he : n=19+33*t := by dsimp [t]; omega
    rw [he]
    certII (17), (8893 + 15444*t), (594), (15 + 26*t), (7)
  · let t := n/11
    have he : n=1+11*t := by dsimp [t]; omega
    rw [he]
    certII (1), (18567 + 204204*t), (44), (422 + 4641*t), (3)

private def rows43890 : List (ℕ × ℕ) := [(38,9), (95,58), (133,69), (209,118), (19,15), (38,7), (19,18), (19,10), (19,2), (209,184), (95,73), (95,8), (19,11), (95,3), (95,33), (19,6), (19,17)]

private theorem solve43890 {n : ℕ} (hn : Hit rows43890 n) : NormalForm (1+278460*n) := by
  simp [Hit,rows43890] at hn
  rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · let t := n/38
    have he : n=9+38*t := by dsimp [t]; omega
    rw [he]
    certII (8), (62654 + 264537*t), (19), (3298 + 13923*t), (1)
  · let t := n/95
    have he : n=58+95*t := by dsimp [t]; omega
    rw [he]
    certII (5), (323014 + 529074*t), (19), (17001 + 27846*t), (2)
  · let t := n/133
    have he : n=69+133*t := by dsimp [t]; omega
    rw [he]
    certII (19), (202253 + 389844*t), (294), (688 + 1326*t), (1)
  · let t := n/209
    have he : n=118+209*t := by dsimp [t]; omega
    rw [he]
    certII (7), (469407 + 831402*t), (209), (2246 + 3978*t), (2)
  · let t := n/19
    have he : n=15+19*t := by dsimp [t]; omega
    rw [he]
    certII (2), (208846 + 264537*t), (19), (10992 + 13923*t), (2)
  · let t := n/38
    have he : n=7+38*t := by dsimp [t]; omega
    rw [he]
    certII (4), (48731 + 264537*t), (19), (2565 + 13923*t), (2)
  · let t := n/19
    have he : n=18+19*t := by dsimp [t]; omega
    rw [he]
    certI (19), (6806150 + 7184268*t), (129), (52761 + 55692*t), (1)
  · let t := n/19
    have he : n=10+19*t := by dsimp [t]; omega
    rw [he]
    certII (2), (278462 + 529074*t), (19), (14656 + 27846*t), (1)
  · let t := n/19
    have he : n=2+19*t := by dsimp [t]; omega
    rw [he]
    certII (16), (6979 + 66300*t), (1399 + 13260*t), (5), (1)
  · let t := n/209
    have he : n=184+209*t := by dsimp [t]; omega
    rw [he]
    certI (1463), (15192382 + 17256564*t), (2169), (7005 + 7956*t), (1)
  · let t := n/95
    have he : n=73+95*t := by dsimp [t]; omega
    rw [he]
    certII (1), (813104 + 1058148*t), (19), (42795 + 55692*t), (5)
  · let t := n/95
    have he : n=8+95*t := by dsimp [t]; omega
    rw [he]
    certII (1), (44554 + 529074*t), (19), (2345 + 27846*t), (10)
  · let t := n/19
    have he : n=11+19*t := by dsimp [t]; omega
    rw [he]
    certII (1), (612616 + 1058148*t), (19), (32243 + 55692*t), (1)
  · let t := n/95
    have he : n=3+95*t := by dsimp [t]; omega
    rw [he]
    certII (5), (33416 + 1058148*t), (19), (1759 + 55692*t), (1)
  · let t := n/95
    have he : n=33+95*t := by dsimp [t]; omega
    rw [he]
    certI (35), (287421 + 827424*t), (104), (2764 + 7956*t), (19)
  · let t := n/19
    have he : n=6+19*t := by dsimp [t]; omega
    rw [he]
    certII (4), (83539 + 264537*t), (19), (4397 + 13923*t), (1)
  · let t := n/19
    have he : n=17+19*t := by dsimp [t]; omega
    rw [he]
    certII (1), (473384 + 529074*t), (19), (24915 + 27846*t), (2)

/-- Every prime with a 43890-coprime index in the full progression admits a normal form. -/
theorem normalForm_of_index_coprime {t : ℕ} (hp : (1+278460*t).Prime)
    (hc : t.Coprime 43890) : NormalForm (1+278460*t) := by
  by_contra hf
  have hp2 := hp.two_le
  have avoid {q : ℕ} (hd : q ∣ 43890) (hq : 1 < q ∧ q ≤ 19) :
      t%q≠0 ∧ (1+278460*t)%q≠0 := by
    constructor
    · intro H
      have H' : q ∣ t.gcd 43890 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero H) hd
      rw [hc.gcd_eq_one] at H'
      exact (by omega : q≠1) (Nat.dvd_one.mp H')
    · intro H
      have he := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero H)).resolve_left (by omega)
      omega
  have h0 : t%1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have hu2 := avoid (q:=2) (by decide) (by decide)
  have H1 := stage (m:=1) (q:=2) (rows:=([] : List (ℕ × ℕ))) (next:=[1])
    (by decide) (by decide) h0 hu2.1 hu2.2 (by decide) (by decide)
  have h1 := H1.resolve_left (by simp [Hit])
  have hu3 := avoid (q:=3) (by decide) (by decide)
  have H2 := stage (m:=2) (q:=3) (rows:=([] : List (ℕ × ℕ))) (next:=[1,5])
    (by decide) (by decide) h1 hu3.1 hu3.2 (by decide) (by decide)
  have h2 := H2.resolve_left (by simp [Hit])
  have hu5 := avoid (q:=5) (by decide) (by decide)
  have H3 := stage (m:=6) (q:=5) (rows:=rows30) (next:=[13,23])
    (by decide) (by decide) h2 hu5.1 hu5.2 (by decide) (by decide)
  have h3 := H3.resolve_left (fun h => hf (solve30 h))
  have hu7 := avoid (q:=7) (by decide) (by decide)
  have H4 := stage (m:=30) (q:=7) (rows:=rows210) (next:=[13,83])
    (by decide) (by decide) h3 hu7.1 hu7.2 (by decide) (by decide)
  have h4 := H4.resolve_left (fun h => hf (solve210 h))
  have hu11 := avoid (q:=11) (by decide) (by decide)
  have H5 := stage (m:=210) (q:=11) (rows:=rows2310) (next:=[503])
    (by decide) (by decide) h4 hu11.1 hu11.2 (by decide) (by decide)
  have h5 := H5.resolve_left (fun h => hf (solve2310 h))
  have hu19 := avoid (q:=19) (by decide) (by decide)
  have H6 := stage (m:=2310) (q:=19) (rows:=rows43890) (next:=[])
    (by decide) (by decide) h5 hu19.1 hu19.2 (by decide) (by decide)
  have h6 := H6.resolve_left (fun h => hf (solve43890 h))
  exact (List.not_mem_nil h6)

/-- The six small prime divisors of the period also have explicit witnesses. -/
theorem normalForm_of_prime_index {t : ℕ} (hp : (1+278460*t).Prime)
    (ht : t.Prime) : NormalForm (1+278460*t) := by
  by_cases h : t ∣ 43890
  · have H : t ∣ [2,3,5,7,11,19].prod := by simpa using h
    have hmem : t ∈ ([2,3,5,7,11,19] : List ℕ) := by
      simp only [List.prod_cons,List.prod_nil,Nat.mul_one,ht.dvd_mul] at H
      rcases H with h | h | h | h | h | h <;>
        first | (have he := ((Nat.dvd_prime (by decide)).mp h).resolve_left ht.ne_one;
                 subst t; decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · certII (1), (37236), (1619), (23), (3)
    · certII (1), (169334), (11289), (15), (1)
    · certII (1), (93863), (15644), (6), (3)
    · certII (1), (195237), (3149), (62), (2)
    · certII (1), (644855), (161214), (4), (1)
    · certII (1), (1058743), (2974), (356), (1)
  · exact normalForm_of_index_coprime hp (ht.coprime_iff_not_dvd.mpr h)

#print axioms normalForm_of_index_coprime
#print axioms normalForm_of_prime_index

end SierpinskiPrimeIndexCover
