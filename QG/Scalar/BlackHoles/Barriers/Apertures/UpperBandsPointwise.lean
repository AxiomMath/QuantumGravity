import QG.Scalar.BlackHoles.Barriers.Apertures.UpperBandsTransfer
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalHighPointwise

/-! Transmission and Gibbs majorants on each upper-band frequency cell. -/

noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
open Set Matrix QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers.UpperBands

def radialCells : List (ℕ × ℕ) :=
  [(173,185), (185,198), (198,212), (212,227), (227,243), (243,260),
   (260,278), (278,298), (298,318), (318,341), (341,365), (365,390),
   (390,417), (417,447), (447,478), (478,511), (511,547), (547,585),
   (585,626), (626,670), (670,717), (717,767), (767,821), (821,878),
   (878,940), (940,1006), (1006,1076), (1076,1151), (1151,1232), (1232,1318),
   (1318,1411), (1411,1509), (1509,1615), (1615,1728), (1728,1849), (1849,1978),
   (1978,2117), (2117,2265), (2265,2424), (2424,2593), (2593,2775), (2775,2969),
   (2969,3177), (3177,3399), (3399,3637), (3637,3892), (3892,4164), (4164,4456),
   (4456,4768), (4768,5102), (5102,5459), (5459,5841), (5841,6250), (6250,6687),
   (6687,7155), (7155,7656), (7656,8192), (8192,8765), (8765,9379), (9379,10036),
   (10036,10738), (10738,11490), (11490,12294), (12294,13155), (13155,14075), (14075,15061),
   (15061,16115), (16115,17243), (17243,18450), (18450,19741), (19741,21123), (21123,22602),
   (22602,24184), (24184,25877), (25877,27688), (27688,29627), (29627,31700), (31700,33919),
   (33919,36294), (36294,38834), (38834,41553), (41553,44462), (44462,47574), (47574,50904),
   (50904,54467), (54467,58280), (58280,62360)]

private def orderedFrom (a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p::ps => decide (0 < p.1 ∧ a ≤ p.1 ∧ p.1 ≤ p.2) && orderedFrom p.2 ps

private theorem orderedFrom_spec (a : ℕ) (ps : List (ℕ × ℕ)) (h : orderedFrom a ps = true) :
    (∀ p ∈ ps, 0 < p.1 ∧ a ≤ p.1 ∧ p.1 ≤ p.2) ∧
      ps.Pairwise (fun a b => a.2 ≤ b.1) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
      have hd : (0 < p.1 ∧ a ≤ p.1 ∧ p.1 ≤ p.2) ∧ orderedFrom p.2 ps = true := by
        simpa only [orderedFrom, Bool.and_eq_true, decide_eq_true_eq] using h
      obtain ⟨hv, ho⟩ := ih p.2 hd.2
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun q hq => (hv q hq).2.1, ho⟩⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hd.1
      · exact ⟨(hv q hq).1, (hd.1.2.1.trans hd.1.2.2).trans (hv q hq).2.1, (hv q hq).2.2⟩

private theorem radialCells_checked : orderedFrom 0 radialCells = true := by decide +kernel

private theorem radialCells_valid (p : ℕ × ℕ) (hp : p ∈ radialCells) :
    0 < p.1 ∧ p.1 ≤ p.2 := by
  have h := (orderedFrom_spec 0 radialCells radialCells_checked).1 p hp
  exact ⟨h.1, h.2.2⟩

private theorem radialCells_order : radialCells.Pairwise (fun a b => a.2 ≤ b.1) :=
  (orderedFrom_spec 0 radialCells radialCells_checked).2

def retainFrom (k j : ℕ) (base : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  base.filter (fun p => 0 < gapNum k j p.1 p.2)

def derivativeFrom (k j : ℕ) (base : List (ℕ × ℕ)) : ℕ :=
  (run k j (retainFrom k j base) (scale,0)).2

private theorem gamma_le_div_of_mesh (F : Barrier) (s : Species) {k l j : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) {z : ℝ} (hz : 0 < z) (hzz : z ≤ freq (j+1))
    (ps : List (ℕ × ℕ)) (hop : ps.Pairwise (fun a b => a.2 ≤ b.1))
    (hvp : ∀ p ∈ ps, (0 < p.1 ∧ p.1 ≤ p.2) ∧ 0 < gapNum k j p.1 p.2)
    (hv : 0 < (run k j ps (scale,0)).2) :
    Γ F s l z ≤ 8*z^2/(scaled ((run k j ps (scale,0)).2))^2 := by
  let cells := ps.map (interval k j)
  have hc : scaled ((run k j ps (scale,0)).2) ≤ forbiddenTransfer cells 1 0 :=
    derivative_le k j ps
  have hs : 0 < scaled ((run k j ps (scale,0)).2) :=
    div_pos (by exact_mod_cast hv) (by norm_num [scale])
  have ho : cells.Pairwise (fun a b => a.right ≤ b.left) := by
    rw [List.pairwise_map]
    exact hop.imp (fun {p q} h => by
      change endpoint p.2 ≤ endpoint q.1
      have h' : (p.2 : ℝ) ≤ q.1 := by exact_mod_cast h
      exact add_le_add_right (div_le_div_of_nonneg_right h' (by norm_num [radialScale])) _)
  have hcell {s : Species} (hne : s ≠ .polar) :
      ∀ c ∈ cells, 2 < c.left ∧ 2 < c.right ∧ c.TransferBounds tortoise ∧
        (freq (j+1))^2+c.rate^2 ≤ min (radialV s l c.left) (radialV s l c.right) := by
    intro c hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact interval_bounds hk hkl hne (hvp p hp).1 (hvp p hp).2
  have hden : 8*z^2/(forbiddenTransfer cells 1 0)^2 ≤ 8*z^2/(scaled ((run k j ps (scale,0)).2))^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hs.le hc _)
  cases s with
  | scalar =>
      exact (gamma_scalar_forbiddenMesh F l hz hzz cells (hs.trans_le hc) ho
        (hcell (by decide))).trans hden
  | odd =>
      exact (gamma_spins_forbiddenMesh F (hk.trans hkl) hz hzz cells (hs.trans_le hc) ho
        (hcell (by decide))).1.trans hden
  | polar =>
      exact (gamma_spins_forbiddenMesh F (hk.trans hkl) hz hzz cells (hs.trans_le hc) ho
        (hcell (by decide))).2.trans hden

private theorem gamma_le_div_of_base (F : Barrier) (s : Species) {k l j : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) {z : ℝ} (hz : 0 < z) (hzz : z ≤ freq (j+1))
    (base : List (ℕ × ℕ)) (ho : base.Pairwise (fun a b => a.2 ≤ b.1))
    (hq : ∀ p ∈ base, 0 < p.1 ∧ p.1 ≤ p.2)
    (hv : 0 < derivativeFrom k j base) :
    Γ F s l z ≤ 8*z^2/(scaled (derivativeFrom k j base))^2 := by
  refine gamma_le_div_of_mesh F s hk hkl hz hzz (retainFrom k j base) (ho.filter _) ?_ hv
  intro p hp
  have h := List.mem_filter.mp hp
  exact ⟨hq p h.1, of_decide_eq_true h.2⟩

theorem gamma_le_div (F : Barrier) (s : Species) {k l j : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) {z : ℝ} (hz : 0 < z) (hzz : z ≤ freq (j+1))
    (hv : 0 < derivativeFrom k j radialCells) :
    Γ F s l z ≤ 8*z^2/(scaled (derivativeFrom k j radialCells))^2 :=
  gamma_le_div_of_base F s hk hkl hz hzz radialCells radialCells_order radialCells_valid hv

attribute [local irreducible] derivativeFrom

def fraction (n d : ℕ) : ℝ := (n : ℝ)/d

def gammaNum (j : ℕ) : ℕ := 8*(j+1)^2*scale^2
def gammaDen (k j : ℕ) : ℕ := max (gammaNum j) (128^2*(derivativeFrom k j radialCells)^2)

private theorem gammaNum_pos (j : ℕ) : 0 < gammaNum j := by
  have h : 0 < scale := by decide
  unfold gammaNum
  positivity

private theorem gammaDen_pos (k j : ℕ) : 0 < gammaDen k j :=
  (gammaNum_pos j).trans_le (le_max_left _ _)

private theorem gamma_cap (F : Barrier) (s : Species) {k l j : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) {z : ℝ} (hz : 0 < z) (hzz : z ≤ freq (j+1)) :
    Γ F s l z ≤ fraction (gammaNum j) (gammaDen k j) := by
  rcases le_total (128^2*(derivativeFrom k j radialCells)^2) (gammaNum j) with h | h
  · rw [gammaDen, max_eq_left h, fraction, div_self (by exact_mod_cast (gammaNum_pos j).ne')]
    have hm : validMode s l := fun _ => hk.trans hkl
    exact (transmission_bounds F hm hz).2
  · have hv : 0 < derivativeFrom k j radialCells := by
      by_contra! hv
      have hv' : derivativeFrom k j radialCells = 0 := by omega
      have he := (gammaNum_pos j).trans_le h
      simp [hv'] at he
    have hsq : z^2 ≤ (freq (j+1))^2 := pow_le_pow_left₀ hz.le hzz _
    have hv' : (derivativeFrom k j radialCells : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    refine (gamma_le_div F s hk hkl hz hzz hv).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)
        ).trans_eq ?_)
    rw [gammaDen, max_eq_right h, fraction]
    norm_num [gammaNum, scaled, freq, scale]
    field_simp
    norm_num

private theorem thermal_compare {z : ℝ} (hz : 0 < z) :
    z*thermal z ≤ (z+1/25)*Real.exp (-(628/25)*z) := by
  let b : ℝ := 628/25
  have hb : (25 : ℝ) ≤ b := by norm_num [b]
  have hD : 0 < Real.exp (b*z)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hle : Real.exp (b*z)-1 ≤ Real.exp (8*Real.pi*z)-1 := by
    gcongr
    dsimp [b]
    linarith [Real.pi_gt_d2]
  have he : 25*z ≤ Real.exp (b*z)-1 := by
    linarith [Real.add_one_le_exp (b*z), mul_le_mul_of_nonneg_right hb hz.le]
  unfold thermal
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ hD hle) hz.le).trans ?_
  calc
    z*(Real.exp (b*z)-1)⁻¹ = (z+z/(Real.exp (b*z)-1))*Real.exp (-(628/25)*z) := by
      change _ = (z+z/(Real.exp (b*z)-1))*Real.exp (-b*z)
      rw [show -b*z = -(b*z) by ring, Real.exp_neg]
      have he' : Real.exp (b*z) ≠ 0 := (Real.exp_pos _).ne'
      generalize Real.exp (b*z) = E at *
      field_simp [hD.ne', he']
      ring
    _ ≤ _ := by
      have hh : z/(Real.exp (b*z)-1) ≤ (1/25 : ℝ) := (div_le_iff₀ hD).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right (add_le_add_right hh z) (Real.exp_pos _).le

private theorem boltzmann_step :
    Real.exp (-(628/25)/128 : ℝ) ≤ 821809/1000000 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (628/25)/128) 6
  norm_num [Finset.sum_range_succ] at he
  rw [show (-(628/25)/128 : ℝ) = -((628/25)/128) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

private theorem boltzmann_cell {j : ℕ} {z : ℝ} (hz : freq j ≤ z) :
    Real.exp (-(628/25)*z) ≤ fraction (821809^j) (1000000^j) := by
  have h := Real.exp_le_exp.mpr (show -(628/25)*z ≤ -(628/25)*freq j by linarith)
  refine h.trans ?_
  rw [show -(628/25)*freq j = (j : ℝ)*(-(628/25)/128) by unfold freq; ring,
    Real.exp_nat_mul, fraction]
  push_cast
  rw [← div_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le boltzmann_step _

def weightNum (j : ℕ) : ℕ := (25*(j+1)+128)*821809^j
def weightDen (j : ℕ) : ℕ := 25*128*1000000^j

private theorem weightDen_pos (j : ℕ) : 0 < weightDen j := by
  unfold weightDen
  positivity

private theorem weight_cap {j : ℕ} {z : ℝ} (hz : 0 < z) (hlo : freq j ≤ z)
    (hhi : z ≤ freq (j+1)) : z*thermal z ≤ fraction (weightNum j) (weightDen j) := by
  refine (thermal_compare hz).trans ((mul_le_mul (add_le_add_left hhi (1/25 : ℝ))
    (boltzmann_cell hlo) (Real.exp_pos _).le (by unfold freq; positivity)).trans_eq ?_)
  norm_num [fraction, weightNum, weightDen, freq]
  field_simp
  ring

def powerNum (_k j : ℕ) : ℕ := gammaNum j*weightNum j
def powerDen (k j : ℕ) : ℕ := gammaDen k j*weightDen j

theorem powerDen_pos (k j : ℕ) : 0 < powerDen k j :=
  Nat.mul_pos (gammaDen_pos k j) (weightDen_pos j)

theorem power_cap (F : Barrier) (s : Species) {k l j : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) {z : ℝ} (hz : 0 < z) (hlo : freq j ≤ z) (hhi : z ≤ freq (j+1)) :
    z*(Γ F s l z*thermal z) ≤ fraction (powerNum k j) (powerDen k j) := by
  rw [show z*(Γ F s l z*thermal z) = Γ F s l z*(z*thermal z) by ring]
  refine (mul_le_mul (gamma_cap F s hk hkl hz hhi) (weight_cap hz hlo hhi)
    (mul_nonneg hz.le (thermal_pos hz).le) (by unfold fraction; positivity)).trans_eq ?_
  simp only [fraction, powerNum, powerDen, Nat.cast_mul, div_mul_div_comm]

def occupationNum (k j : ℕ) : ℕ :=
  if j = 0 then 8*scale^2*weightNum 0 else 128*powerNum k j

def occupationDen (k j : ℕ) : ℕ :=
  if j = 0 then 128*(derivativeFrom k 0 radialCells)^2*weightDen 0 else j*powerDen k j

theorem occupationDen_pos {k : ℕ} (hv : 0 < derivativeFrom k 0 radialCells) (j : ℕ) :
    0 < occupationDen k j := by
  unfold occupationDen
  split_ifs with h
  · exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hv _)) (weightDen_pos 0)
  · exact Nat.mul_pos (Nat.pos_of_ne_zero h) (powerDen_pos k j)

theorem occupation_cap (F : Barrier) (s : Species) {k l j : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) (hv : 0 < derivativeFrom k 0 radialCells) {z : ℝ}
    (hz : 0 < z) (hlo : freq j ≤ z) (hhi : z ≤ freq (j+1)) :
    Γ F s l z*thermal z ≤ fraction (occupationNum k j) (occupationDen k j) := by
  by_cases hj : j = 0
  · subst j
    have hg := gamma_le_div F s hk hkl hz hhi hv
    have hw := weight_cap hz hlo hhi
    have hd : 0 < (scaled (derivativeFrom k 0 radialCells))^2 := by
      have hp : (0 : ℝ) < derivativeFrom k 0 radialCells := by exact_mod_cast hv
      exact pow_pos (div_pos hp (by norm_num [scale])) _
    have hgz : Γ F s l z ≤ z*(8*z/(scaled (derivativeFrom k 0 radialCells))^2) := hg.trans_eq (by ring)
    have ha : Γ F s l z*thermal z ≤ (8*z/(scaled (derivativeFrom k 0 radialCells))^2)*(z*thermal z) := by
      have h := mul_le_mul_of_nonneg_right hgz (thermal_pos hz).le
      convert h using 1
      ring
    refine ha.trans ((mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by norm_num)) hd.le)
      hw (mul_nonneg hz.le (thermal_pos hz).le)
      (div_nonneg (mul_nonneg (by norm_num) (by norm_num [freq] : (0 : ℝ) ≤ freq (0+1))) hd.le)).trans_eq ?_)
    have hm : (derivativeFrom k 0 radialCells : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    norm_num [occupationNum, occupationDen, fraction, scaled, freq, scale]
    field_simp
    ring
  · have hs : 0 < freq j := by
      unfold freq
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (by norm_num)
    have h := power_cap F s hk hkl hz hlo hhi
    have hp : 0 ≤ fraction (powerNum k j) (powerDen k j) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      _ = (z*(Γ F s l z*thermal z))/z := by field_simp
      _ ≤ fraction (powerNum k j) (powerDen k j)/z := div_le_div_of_nonneg_right h hz.le
      _ ≤ fraction (powerNum k j) (powerDen k j)/freq j :=
        div_le_div_of_nonneg_left hp hs hlo
      _ = _ := by
        simp [occupationNum, occupationDen, hj, fraction, freq]
        have hD : (powerDen k j : ℝ) ≠ 0 := by exact_mod_cast (powerDen_pos k j).ne'
        have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
        field_simp

theorem entropy_cap (F : Barrier) (s : Species) {k l j : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) (hv : 0 < derivativeFrom k 0 radialCells) {z : ℝ}
    (hz : 0 < z) (hlo : freq j ≤ z) (hhi : z ≤ freq (j+1)) :
    boson (Γ F s l z*thermal z) ≤ 36*fraction (occupationNum k j) (occupationDen k j)+1/10^15 := by
  have hm : validMode s l := fun _ => hk.trans hkl
  have ht := (transmission_bounds F hm hz).1
  have h := boson_gibbs_le (a := 36) (by norm_num) (mul_pos ht (thermal_pos hz))
  have hexp : Real.exp (-36 : ℝ) ≤ (1/(27/10)^36 : ℝ) := by
    rw [Real.exp_neg, show (36 : ℝ) = (36 : ℕ)*(1 : ℝ) by norm_num, Real.exp_nat_mul, one_div]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hsmall : Real.exp (-36 : ℝ) ≤ 1/2 := hexp.trans (by norm_num)
  have htail : Real.exp (-36 : ℝ)/(1-Real.exp (-36 : ℝ)) ≤ 1/10^15 := by
    refine (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num : (0 : ℝ) < 1/2)
      (show (1/2 : ℝ) ≤ 1-Real.exp (-36 : ℝ) by linarith)).trans ?_
    exact (div_le_div_of_nonneg_right hexp (by norm_num : (0 : ℝ) ≤ 1/2)).trans (by norm_num)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (occupation_cap F s hk hkl hv hz hlo hhi)
    (by norm_num)) htail)

end QG.Scalar.Barriers.UpperBands
