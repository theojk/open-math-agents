import SierpinskiFiveCofactor
import Mathlib.Tactic

/-! Polynomial witnesses on the residual progression for which 25 divides p + 4.
The tables contain explicit normal forms, valid for every natural parameter. -/

namespace SierpinskiCofactorFiveProgressions

open SierpinskiFiveCofactor (NormalForm)

private abbrev candidate (n : ℕ) := 3341521 + 20884500 * n

local macro "certII " r:term "," s:term "," k:term "," h:term "," w:term : tactic =>
  `(tactic| exact ⟨$r, $s, $k, by positivity, by positivity, by positivity,
    ⟨$h, by ring⟩, Or.inl ⟨$w, by ring⟩⟩)

local macro "certI " r:term "," s:term "," k:term "," h:term "," w:term : tactic =>
  `(tactic| exact ⟨$r, $s, $k, by positivity, by positivity, by positivity,
    ⟨$h, by ring⟩, Or.inr ⟨$w, by ring⟩⟩)

private theorem cover19 (r u : ℕ) (hr : r < 19) :
    NormalForm (candidate (r + 19 * u)) ∨ r ∈ [7, 12, 17] := by
  unfold candidate
  interval_cases r
  · left
    certI (35), (1124560 + 133541460 * u), (1119), (1005 + 119340 * u), (19)
  · left
    certII (1), (4845208 + 79361100 * u), (19), (255011 + 4176900 * u), (1)
  · left
    certII (2), (4511054 + 39680550 * u), (19), (237424 + 2088450 * u), (1)
  · left
    certI (5), (6113223 + 36756720 * u), (44), (138937 + 835380 * u), (19)
  · left
    certI (950), (6749167 + 30825522 * u), (369), (18293 + 83538 * u), (1)
  · left
    certI (95), (15654142 + 57641220 * u), (69), (226873 + 835380 * u), (1)
  · left
    certII (4), (6432427 + 19840275 * u), (19), (338549 + 1044225 * u), (1)
  · exact Or.inr (by decide)
  · left
    certI (19), (25114161 + 58476600 * u), (14), (1793870 + 4176900 * u), (1)
  · left
    certII (5), (7671259 + 15912000 * u), (479454 + 994500 * u), (16), (1)
  · left
    certI (95), (27651254 + 51710022 * u), (619), (44671 + 83538 * u), (10)
  · left
    certI (23307104 + 39680550 * u), (285905817149115 + 973514387295450 * u + 828708446475000 * u ^ 2), (285905840456219 + 973514426976000 * u + 828708446475000 * u ^ 2), (1), (2)
  · exact Or.inr (by decide)
  · left
    certI (19), (373203818 + 538820100 * u), (129), (2893053 + 4176900 * u), (1)
  · left
    certII (1), (29572454 + 39680550 * u), (19), (1556445 + 2088450 * u), (2)
  · left
    certI (1615), (139935306 + 175380660 * u), (3569), (39209 + 49140 * u), (1)
  · left
    certII (2), (16874677 + 19840275 * u), (19), (888141 + 1044225 * u), (2)
  · exact Or.inr (by decide)
  · left
    certI (18963127 + 19840275 * u), (378526492213851 + 792070831822725 * u + 414354223237500 * u ^ 2), (189263255588489 + 396035425831500 * u + 207177111618750 * u ^ 2), (2), (2)

private theorem cover23 (r u : ℕ) (hr : r < 23) :
    NormalForm (candidate (r + 23 * u)) ∨ r ∈ [1, 2, 9, 21] := by
  unfold candidate
  interval_cases r
  · left
    certII (10), (33527 + 4819500 * u), (11179 + 1606500 * u), (3), (2)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · left
    certI (1), (23), (4), (6), (2295479 + 16707600 * u)
  · left
    certII (1), (2482274 + 13724100 * u), (69), (35975 + 198900 * u), (7)
  · left
    certI (23), (8433706 + 37592100 * u), (9), (937081 + 4176900 * u), (1)
  · left
    certII (1), (23), (24), (1), (1118683 + 4176900 * u)
  · left
    certI (1242), (6489396 + 20845825 * u), (539), (12042 + 38675 * u), (2)
  · left
    certI (23), (66438135 + 187264350 * u), (269), (246982 + 696150 * u), (6)
  · exact Or.inr (by decide)
  · left
    certII (2), (3031237 + 6862050 * u), (69), (43931 + 99450 * u), (7)
  · left
    certI (23), (99308522 + 204668100 * u), (49), (2026705 + 4176900 * u), (1)
  · left
    certII (14), (3627937 + 6862050 * u), (69), (52579 + 99450 * u), (1)
  · left
    certII (2), (27484009 + 48034350 * u), (69), (398319 + 696150 * u), (1)
  · left
    certI (23), (138861949 + 225552600 * u), (54), (2571518 + 4176900 * u), (1)
  · left
    certI (23), (809417845 + 1228008600 * u), (294), (2753122 + 4176900 * u), (1)
  · left
    certII (7), (9642674 + 13724100 * u), (69), (139749 + 198900 * u), (1)
  · left
    certII (3), (11945944 + 16011450 * u), (299), (39953 + 53550 * u), (2)
  · left
    certII (1), (23), (4), (6), (3297935 + 4176900 * u)
  · left
    certI (1242), (922045700 + 1106839825 * u), (28619), (32218 + 38675 * u), (2)
  · left
    certI (23), (36001246 + 41072850 * u), (59), (610191 + 696150 * u), (6)
  · exact Or.inr (by decide)
  · left
    certII (1), (92560118 + 96068700 * u), (69), (1341451 + 1392300 * u), (1)

private theorem cover29 (r u : ℕ) (hr : r < 29) :
    NormalForm (candidate (r + 29 * u)) ∨ r ∈ [1, 16, 24, 25] := by
  unfold candidate
  interval_cases r
  · left
    certI (87), (1951141 + 353644200 * u), (254), (7682 + 1392300 * u), (1)
  · exact Or.inr (by decide)
  · left
    certII (15), (601474 + 8075340 * u), (29), (20741 + 278460 * u), (1)
  · left
    certII (5), (1319901 + 12113010 * u), (29), (45514 + 417690 * u), (2)
  · left
    certII (7), (2482277 + 17304300 * u), (174), (14266 + 99450 * u), (1)
  · left
    certI (1015), (1465166 + 8234460 * u), (69), (21249 + 119340 * u), (1)
  · left
    certII (3), (4288285 + 20188350 * u), (29), (147872 + 696150 * u), (2)
  · left
    certII (5), (1993774 + 8075340 * u), (29), (68751 + 278460 * u), (3)
  · left
    certII (3), (2272234 + 8075340 * u), (29), (78353 + 278460 * u), (5)
  · left
    certII (1), (2550694 + 8075340 * u), (29), (87955 + 278460 * u), (15)
  · left
    certI (7072885 + 20188350 * u), (51750719364934 + 295427313376650 * u + 421623595575000 * u ^ 2), (51750726437819 + 295427333565000 * u + 421623595575000 * u ^ 2), (1), (6)
  · left
    certII (10), (4661421 + 12113010 * u), (29), (160739 + 417690 * u), (1)
  · left
    certII (2), (8465185 + 20188350 * u), (29), (291903 + 696150 * u), (3)
  · left
    certI (27484005 + 60565050 * u), (260472569357383 + 1147979344279950 * u + 1264870786725000 * u ^ 2), (130236298420694 + 573989702422500 * u + 632435393362500 * u ^ 2), (2), (1)
  · left
    certII (1), (5914491 + 12113010 * u), (29), (203948 + 417690 * u), (10)
  · left
    certII (3), (21107270 + 40376700 * u), (29), (727837 + 1392300 * u), (1)
  · exact Or.inr (by decide)
  · left
    certII (6), (11945935 + 20188350 * u), (29), (411929 + 696150 * u), (1)
  · left
    certII (1), (12642085 + 20188350 * u), (29), (435934 + 696150 * u), (6)
  · left
    certII (1), (16005882 + 24226020 * u), (29), (551927 + 835380 * u), (5)
  · left
    certII (2), (42103155 + 60565050 * u), (29), (1451833 + 2088450 * u), (1)
  · left
    certII (1), (29461070 + 40376700 * u), (29), (1015899 + 1392300 * u), (3)
  · left
    certII (1), (46280055 + 60565050 * u), (29), (1595864 + 2088450 * u), (2)
  · left
    certII (1), (96737010 + 121130100 * u), (29), (3335759 + 4176900 * u), (1)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · left
    certI (36422570 + 40376700 * u), (686174242235137 + 1521334285953300 * u + 843247191150000 * u ^ 2), (228724759552569 + 507111442110000 * u + 281082397050000 * u ^ 2), (3), (1)
  · left
    certI (11344461 + 12113010 * u), (221891015173679 + 473846779395990 * u + 252974157345000 * u ^ 2), (22189102651814 + 47384679150900 * u + 25297415734500 * u ^ 2), (10), (1)
  · left
    certII (5), (23524302 + 24226020 * u), (29), (811183 + 835380 * u), (1)

private theorem cover43 (r u : ℕ) (hr : r < 43) :
    NormalForm (candidate (r + 43 * u)) ∨ r ∈ [5, 7, 11, 26, 31, 36, 40] := by
  unfold candidate
  interval_cases r
  · left
    certI (1), (373007 + 100245600 * u), (24), (15542 + 4176900 * u), (43)
  · left
    certII (1), (484523 + 17960670 * u), (129), (3756 + 139230 * u), (10)
  · left
    certII (1), (9022130 + 179606700 * u), (129), (69939 + 1392300 * u), (1)
  · left
    certI (1), (86), (29), (3), (4450827 + 60565050 * u)
  · left
    certII (1), (43), (44), (1), (404091 + 4176900 * u)
  · exact Or.inr (by decide)
  · left
    certI (731), (556462050 + 3884394150 * u), (31619), (17599 + 122850 * u), (2)
  · exact Or.inr (by decide)
  · left
    certI (2150), (164377607 + 866205522 * u), (10369), (15853 + 83538 * u), (1)
  · left
    certII (5), (588622 + 2763180 * u), (129), (4563 + 21420 * u), (13)
  · left
    certII (31), (1370714 + 5801250 * u), (274149 + 1160250 * u), (5), (1)
  · exact Or.inr (by decide)
  · left
    certII (13), (3907010 + 13815900 * u), (129), (30287 + 107100 * u), (1)
  · left
    certII (26), (2114155 + 6907950 * u), (129), (16389 + 53550 * u), (1)
  · left
    certI (1), (12379166 + 37592100 * u), (9), (1375463 + 4176900 * u), (43)
  · left
    certII (1), (4870910 + 13815900 * u), (129), (37759 + 107100 * u), (13)
  · left
    certII (2), (33749365 + 89803350 * u), (129), (261623 + 696150 * u), (1)
  · left
    certI (35837815 + 89803350 * u), (99561900904373 + 498969808441650 * u + 625166021025000 * u ^ 2), (49780968371094 + 249484949122500 * u + 312583010512500 * u ^ 2), (2), (1)
  · left
    certI (1806), (44079293 + 104372775 * u), (2099), (21001 + 49725 * u), (2)
  · left
    certI (731), (9251005 + 20761650 * u), (169), (54744 + 122850 * u), (2)
  · left
    certII (65), (1295482 + 2763180 * u), (129), (10043 + 21420 * u), (1)
  · left
    certI (387), (10244491 + 20818200 * u), (314), (32627 + 66300 * u), (7)
  · left
    certI (7120010 + 13815900 * u), (25543754554459 + 99131885414100 * u + 96179387850000 * u ^ 2), (25543761674469 + 99131899230000 * u + 96179387850000 * u ^ 2), (1), (13)
  · left
    certII (3), (10748621 + 19956300 * u), (2924), (3676 + 6825 * u), (3)
  · left
    certII (1), (43), (4), (11), (2346835 + 4176900 * u)
  · left
    certII (2), (4041955 + 6907950 * u), (129), (31333 + 53550 * u), (13)
  · exact Or.inr (by decide)
  · left
    certI (22688926 + 35921340 * u), (99764970147019 + 315897880776660 * u + 250066408410000 * u ^ 2), (19952998567189 + 63179583339600 * u + 50013281682000 * u ^ 2), (5), (1)
  · left
    certII (5), (23524306 + 35921340 * u), (129), (182359 + 278460 * u), (1)
  · left
    certI (129), (28167848 + 41536950 * u), (179), (157363 + 232050 * u), (6)
  · left
    certI (1806), (541951897 + 772676775 * u), (15539), (34877 + 49725 * u), (2)
  · exact Or.inr (by decide)
  · left
    certI (10333010 + 13815900 * u), (53799378953087 + 143866484414100 * u + 96179387850000 * u ^ 2), (4138414560469 + 11066653710000 * u + 7398414450000 * u ^ 2), (13), (1)
  · left
    certII (1), (86), (29), (3), (1610535 + 2088450 * u)
  · left
    certII (10), (14268293 + 17960670 * u), (129), (110607 + 139230 * u), (1)
  · left
    certI (73429915 + 89803350 * u), (417980734082273 + 1022364616741650 * u + 625166021025000 * u ^ 2), (208990403756094 + 511182353272500 * u + 312583010512500 * u ^ 2), (2), (1)
  · exact Or.inr (by decide)
  · left
    certI (35), (97356573 + 112656960 * u), (944), (103132 + 119340 * u), (43)
  · left
    certI (6130405 + 6907950 * u), (37873191624039 + 85353621907050 * u + 48089693925000 * u ^ 2), (1456661452094 + 3282831877500 * u + 1849603612500 * u ^ 2), (26), (1)
  · left
    certI (2516422 + 2763180 * u), (15953667225263 + 35036140742820 * u + 19235877570000 * u ^ 2), (245441072949 + 539017592400 * u + 295936578000 * u ^ 2), (65), (1)
  · exact Or.inr (by decide)
  · left
    certI (387), (1059450935 + 1106812200 * u), (16694), (63463 + 66300 * u), (7)
  · left
    certI (1), (43), (4), (11), (16381219 + 16707600 * u)

private theorem cover523 (u : ℕ) : NormalForm (candidate (523 + 1247 * u)) := by
  unfold candidate
  certI (242798750 + 578732700 * u), (303906904076071 + 1448779562517300 * u + 1726649010450000 * u ^ 2), (33767460763869 + 160975571250000 * u + 191849890050000 * u ^ 2), (9), (1)

private theorem cover828 (u : ℕ) : NormalForm (candidate (828 + 1247 * u)) := by
  unfold candidate
  certI (46121910 + 69447924 * u), (91386306068265 + 275209367522076 * u + 207197881254000 * u ^ 2), (1218484695869 + 3669459159600 * u + 2762638416720 * u ^ 2), (75), (1)

private theorem cover953 (u : ℕ) : NormalForm (candidate (953 + 1247 * u)) := by
  unfold candidate
  certII (377), (3520119 + 4605300 * u), (2924), (1204 + 1575 * u), (3)

/-- These are the indices left by the three certificate tables. -/
def exceptions : List ℕ := [54, 74, 83, 117, 306, 349, 480, 509, 547, 552, 779, 857, 871, 900, 982]

private theorem combine : ∀ x : Fin 1247,
    x.val % 29 ∈ [1, 16, 24, 25] → x.val % 43 ∈ [5, 7, 11, 26, 31, 36, 40] →
    x.val % 29 ≠ 24 → x.val % 43 ≠ 26 →
    x.val ≠ 523 → x.val ≠ 828 → x.val ≠ 953 → x.val ∈ exceptions := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 12000000 in
  decide +kernel

theorem normalForm_of_outside (n : ℕ) (hp : Nat.Prime (3341521 + 20884500 * n))
    (hout : n % 1247 ∉ exceptions) : NormalForm (3341521 + 20884500 * n) := by
  change NormalForm (candidate n)
  have h29 := cover29 (n % 29) (n / 29) (Nat.mod_lt _ (by decide))
  have h43 := cover43 (n % 43) (n / 43) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_add_div] at h29 h43
  rcases h29 with h | hm29
  · exact h
  rcases h43 with h | hm43
  · exact h
  have prime_avoid (d : ℕ) (hd : d = 29 ∨ d = 43) : ¬ d ∣ (3341521 + 20884500 * n) := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h1 | h2 <;> omega
  have a29 : n % 29 ≠ 24 := by
    intro h
    apply prime_avoid 29 (Or.inl rfl)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have a43 : n % 43 ≠ 26 := by
    intro h
    apply prime_avoid 43 (Or.inr rfl)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  by_cases h1 : n % 1247 = 523
  · have h := cover523 (n / 1247)
    rwa [← h1, Nat.mod_add_div] at h
  by_cases h2 : n % 1247 = 828
  · have h := cover828 (n / 1247)
    rwa [← h2, Nat.mod_add_div] at h
  by_cases h3 : n % 1247 = 953
  · have h := cover953 (n / 1247)
    rwa [← h3, Nat.mod_add_div] at h
  have from29 : n % 1247 % 29 = n % 29 := Nat.mod_mod_of_dvd _ (by decide)
  have from43 : n % 1247 % 43 = n % 43 := Nat.mod_mod_of_dvd _ (by decide)
  exact (hout (combine ⟨n % 1247, Nat.mod_lt _ (by decide)⟩ (from29 ▸ hm29)
    (from43 ▸ hm43) (from29 ▸ a29) (from43 ▸ a43) h1 h2 h3)).elim

/-- A single affine identity covers one fifth of every exceptional
class modulo 1247. It also applies to any p in this class modulo 5625. -/
theorem normalForm_mod_5625 {p : ℕ} (h : p % 5625 = 4771) : NormalForm p := by
  let t := p/5625
  have he : p=4771+5625*t := by dsimp [t]; omega
  rw [he]
  certI (75), (419 + 494*t), (494), (1+t), (15)

theorem normalForm_of_index_one {n : ℕ} (h : n%5=1) :
    NormalForm (3341521+20884500*n) := normalForm_mod_5625 (by omega)


/-- Three further lifts of the cofactor-five progression have fixed
Type I parameters. Each congruence extends every one of the fifteen
classes modulo 1247. -/
theorem normalForm_of_five_adic_lifts {n : ℕ}
    (hn : n%125=78 ∨ n%15125=7492 ∨ n%11875=7199) :
    NormalForm (3341521+20884500*n) := by
  rcases hn with h | h | h
  · let t := n/125
    have he : n=78+125*t := by dsimp [t]; omega
    rw [he]
    certI (56250), (283628295 + 453602058*t), (48869), (5805 + 9282*t), (1)
  · let t := n/15125
    have he : n=7492+15125*t := by dsimp [t]; omega
    rw [he]
    certI (1375), (2068714148309 + 4176272462544*t), (24996244), (82761 + 167076*t), (275)
  · let t := n/11875
    have he : n=7199+11875*t := by dsimp [t]; omega
    rw [he]
    certI (15625), (997974571391 + 1646157056544*t), (9852744), (101289 + 167076*t), (19)

/-- A factor 19 gives a lift in the remaining coarse class n = 0 modulo 5. -/
theorem normalForm_of_index_eighty {n : ℕ} (h : n%95=80) :
    NormalForm (3341521+20884500*n) := by
  let t := n/95
  have he : n=80+95*t := by dsimp [t]; omega
  rw [he]
  certI (190), (26010251 + 30825522*t), (369), (70489 + 83538*t), (25)

/-- The residue restrictions that a counterexample in this progression
would still have to satisfy. -/
def Remaining (n : ℕ) : Prop :=
  n%1247 ∈ exceptions ∧ n%5≠1 ∧ n%125≠78 ∧ n%15125≠7492 ∧ n%11875≠7199 ∧ n%95≠80

theorem normalForm_of_not_remaining {n : ℕ} (hp : (3341521+20884500*n).Prime)
    (hn : ¬ Remaining n) : NormalForm (3341521+20884500*n) := by
  by_contra h
  exact hn ⟨Classical.byContradiction fun h' => h (normalForm_of_outside n hp h'),
    fun h' => h (normalForm_of_index_one h'),
    fun h' => h (normalForm_of_five_adic_lifts (Or.inl h')),
    fun h' => h (normalForm_of_five_adic_lifts (Or.inr (Or.inl h'))),
    fun h' => h (normalForm_of_five_adic_lifts (Or.inr (Or.inr h'))),
    fun h' => h (normalForm_of_index_eighty h')⟩

/-- A possible failure must satisfy the prior restrictions and both
of the extra congruence tests. -/
theorem restrictions {n : ℕ} (hp : (3341521+20884500*n).Prime)
    (hn : ¬ NormalForm (3341521+20884500*n)) :
    Remaining n ∧ n%19 ∈ [12,17] ∧ n%23 ∈ [1,9,21] := by
  have h19 := cover19 (n%19) (n/19) (Nat.mod_lt _ (by decide))
  have h23 := cover23 (n%23) (n/23) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_add_div] at h19 h23
  have h19' := h19.resolve_left hn
  have h23' := h23.resolve_left hn
  have avoid (d : ℕ) (hd : d=19 ∨ d=23) : ¬ d ∣ (3341521+20884500*n) := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h1 | h2 <;> omega
  have a19 : n%19≠7 := by
    intro h
    apply avoid 19 (Or.inl rfl)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have a23 : n%23≠2 := by
    intro h
    apply avoid 23 (Or.inr rfl)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h19' h23' ⊢
  exact ⟨Classical.byContradiction (fun h' => hn (normalForm_of_not_remaining hp h')), by tauto, by tauto⟩

#print axioms restrictions
#print axioms normalForm_of_not_remaining
#print axioms normalForm_of_index_eighty
#print axioms normalForm_of_five_adic_lifts
#print axioms normalForm_mod_5625
#print axioms normalForm_of_index_one
#print axioms normalForm_of_outside

end SierpinskiCofactorFiveProgressions
