import QG.Scalar.Scattering.Shifts.HardShiftChartInverse
import QG.Scalar.Scattering.Shifts.HardShiftSpinAction

/-! Uniform travel of the two hard columns on the physical shift mask.
Cancelling the mass in the boosted rest legs separates the angular and
energy changes from the outer boost on the recoil error. The boost price
and radius bound absorb both powers of the outer boost factor. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShiftChart_hardLeg hardShift_cone_of_future
  from QG.Scalar.Scattering.Shifts.HardShiftSpinAction
open private rest_mem_cone from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private invariantMass_reverse boostLinear from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

private def travelLeg (P : Four) (v : Space3) : Four :=
  boostTo P (invariantMass P • ((1/2 : ℝ), v))

private theorem restLeg_eq_travelInput (P : Four) (n : Space3) (j : Fin 2) :
    restLeg P n j = invariantMass P • ((1/2 : ℝ), opposite 1 n j) := by
  apply Prod.ext
  · change invariantMass P / 2 = invariantMass P * (1/2)
    ring
  · fin_cases j <;> simp [restLeg, opposite, smul_smul, div_eq_mul_inv, neg_mul]

private theorem travelLeg_formula (P : Four) (hP : P ∈ futureCone) (v : Space3) :
    travelLeg P v =
      (P.1/2 + ⟪P.2,v⟫_ℝ,
        invariantMass P • v + ((1/2 : ℝ) + ⟪P.2,v⟫_ℝ / (P.1 + invariantMass P)) • P.2) := by
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have he : 0 < P.1 := (norm_nonneg _).trans_lt hP
  apply Prod.ext
  · change (P.1 * (m * (1/2)) + ⟪P.2,m • v⟫_ℝ) / m = _
    rw [real_inner_smul_right]
    field_simp [hm.ne']
  · change m • v + ((m * (1/2) + ⟪P.2,m • v⟫_ℝ / (P.1 + m)) / m) • P.2 = _
    rw [real_inner_smul_right]
    congr 2
    change (m * (1/2) + m * ⟪P.2,v⟫_ℝ / (P.1 + m)) / m =
      1/2 + ⟪P.2,v⟫_ℝ / (P.1 + m)
    field_simp [hm.ne', (add_pos he hm).ne']

private theorem travel_mass_bounds (P : Four) (hP : P ∈ futureCone) :
    P.1 - ‖P.2‖ ≤ invariantMass P ∧ invariantMass P ≤ P.1 := by
  have hm := (invariantMass_pos_of_future P hP).le
  have he : ‖P.2‖ ≤ P.1 := hP.le
  have hsq := invariantMass_sq_of_future P hP
  exact ⟨(sq_le_sq₀ (sub_nonneg.mpr he) hm).mp (by
      nlinarith [mul_nonneg (norm_nonneg P.2) (sub_nonneg.mpr he)]),
    (sq_le_sq₀ hm ((norm_nonneg _).trans he)).mp (by nlinarith [sq_nonneg ‖P.2‖])⟩

private theorem travel_inner_div_le (P : Four) (hP : P ∈ futureCone) (v : Space3) :
    |⟪P.2,v⟫_ℝ / (P.1 + invariantMass P)| ≤ ‖v‖ := by
  have hm := invariantMass_pos_of_future P hP
  have he : ‖P.2‖ < P.1 := hP
  have hd : 0 < P.1 + invariantMass P := by linarith [norm_nonneg P.2]
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm ‖v‖]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private theorem travel_boost_spatial (P : Four) (hP : P ∈ futureCone) (q : Four) :
    ‖(boostTo P q).2‖ ≤ 3 * (P.1 / invariantMass P) * ‖q‖ := by
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have he : ‖P.2‖ < P.1 := hP
  have hratio : 1 ≤ P.1 / m := (le_div_iff₀ hm).mpr (by
    rw [one_mul]
    change invariantMass P ≤ P.1
    exact (travel_mass_bounds P hP).2)
  have hc : |(q.1 + ⟪P.2,q.2⟫_ℝ / (P.1 + m))/m| ≤ (2*‖q‖)/m := by
    rw [abs_div, abs_of_pos hm, div_le_div_iff_of_pos_right hm, two_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (by simpa only [Real.norm_eq_abs] using norm_fst_le q)
        ((travel_inner_div_le P hP q.2).trans (norm_snd_le q)))
  change ‖q.2 + ((q.1 + ⟪P.2,q.2⟫_ℝ / (P.1 + m))/m) • P.2‖ ≤ _
  calc
    _ ≤ ‖q.2‖ + |(q.1 + ⟪P.2,q.2⟫_ℝ / (P.1 + m))/m| * ‖P.2‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le q.2
        (((q.1 + ⟪P.2,q.2⟫_ℝ / (P.1 + m))/m) • P.2)
    _ ≤ ‖q‖ + ((2*‖q‖)/m) * P.1 := add_le_add (norm_snd_le q)
      (mul_le_mul hc he.le (norm_nonneg _) (by positivity))
    _ ≤ (P.1/m) * ‖q‖ + ((2*‖q‖)/m) * P.1 :=
      add_le_add (le_mul_of_one_le_left (norm_nonneg q) hratio) le_rfl
    _ = _ := by change _ = 3 * (P.1 / m) * ‖q‖; ring

private theorem travel_recoil_rest (R : Four) (hR : R ∈ futureCone) {m d : ℝ}
    (hd : 0 ≤ d) (ht : R.1 = m - d) (hx : ‖R.2‖ = d) (v : Space3) (hv : ‖v‖ ≤ 1/2) :
    ‖travelLeg R v - m • ((1/2 : ℝ), v)‖ ≤ 2*d := by
  obtain ⟨hlo, hhi⟩ := travel_mass_bounds R hR
  have hm : |invariantMass R - m| ≤ 2*d := by
    rw [ht, hx] at hlo
    rw [ht] at hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinner : |⟪R.2,v⟫_ℝ| ≤ d/2 := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [hx, show d/2 = d * (1/2) by ring]
    exact mul_le_mul_of_nonneg_left hv hd
  rw [travelLeg_formula R hR, Prod.norm_def, max_le_iff]
  constructor
  · change ‖R.1/2 + ⟪R.2,v⟫_ℝ - m*(1/2)‖ ≤ 2*d
    rw [Real.norm_eq_abs, ht,
      show (m-d)/2 + ⟪R.2,v⟫_ℝ - m*(1/2) = ⟪R.2,v⟫_ℝ + -(d/2) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg (div_nonneg hd (by norm_num))]; linarith)
  · let s : ℝ := 1/2 + ⟪R.2,v⟫_ℝ / (R.1 + invariantMass R)
    have hs : |s| ≤ 1 := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      linarith [travel_inner_div_le R hR v])
    change ‖invariantMass R • v + s • R.2 - m • v‖ ≤ 2*d
    rw [add_sub_right_comm, ← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx]
    nlinarith [mul_le_mul hm hv (norm_nonneg v) (show 0 ≤ 2*d by positivity),
      mul_le_mul_of_nonneg_right hs hd]

private theorem travel_window (c : Constants) {B : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass/2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) :
    0 ≤ scale c k ∧ scale c k ≤ 1 ∧
      (energy k / Canonical.HardShift.mass k)^2 * Canonical.HardShift.ratio k ≤ (scale c k)^3 := by
  have hP := future_total_of_massShell hk
  have he : 0 < energy k := (norm_nonneg _).trans_lt hP
  have hmass : 0 < Canonical.HardShift.mass k := hk.2
  have hr : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
  have hc := hardShift_mass_pos c
  have hs : 0 ≤ scale c k := div_nonneg he.le hc.le
  have hp : arguments k ∈ positiveWindow := ⟨he, hmass, hr⟩
  obtain ⟨heB, hboost, _, hrad⟩ :=
    hardShiftMask_closedBounds c hB hp (subset_tsupport _ hm)
  change energy k ≤ 3*B/8 at heB
  have hs₁ : scale c k ≤ 1 := (div_le_one hc).mpr (by linarith)
  have hratio : 1 ≤ energy k / Canonical.HardShift.mass k := (le_div_iff₀ hmass).mpr (by
    rw [one_mul]
    change invariantMass (total k) ≤ (total k).1
    exact (travel_mass_bounds (total k) hP).2)
  change (energy k / Canonical.HardShift.mass k)^4 * scale c k ≤ 1 at hboost
  change Canonical.HardShift.ratio k / (scale c k)^4 ≤ 1 at hrad
  have hr₁ := (div_le_one (pow_pos (div_pos he hc) 4)).mp hrad
  refine ⟨hs, hs₁, ?_⟩
  calc
    _ ≤ (energy k / Canonical.HardShift.mass k)^2 * (scale c k)^4 :=
      mul_le_mul_of_nonneg_left hr₁ (sq_nonneg _)
    _ = ((energy k / Canonical.HardShift.mass k)^2 * scale c k) * (scale c k)^3 := by ring
    _ ≤ 1 * (scale c k)^3 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hratio (by decide)) hs).trans hboost)
      (pow_nonneg hs _)
    _ = _ := one_mul _

private theorem travel_opposite_norm {n : Space3} (hn : ‖n‖ = 1) (j : Fin 2) :
    ‖opposite 1 n j‖ = 1/2 := by
  fin_cases j <;> norm_num [opposite, norm_smul, Real.norm_eq_abs, hn]

private theorem travel_cap {k : Shell 3} {z : Sample} (hn : ‖direction k‖ = 1)
    (hρ : 0 ≤ Canonical.HardShift.ratio k) (hz : activeSample k z) (j : Fin 2) :
    ‖opposite 1 z.2.val j - opposite 1 (direction k) j‖ ≤ Canonical.HardShift.ratio k := by
  have hz₁ : ‖z.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.property
  have hcap := hz.2
  have hnorm : ‖z.2.val - direction k‖ ≤ 2 * Canonical.HardShift.ratio k := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, hz₁, hn,
      show ⟪z.2.val,direction k⟫_ℝ = ⟪direction k,z.2.val⟫_ℝ from real_inner_comm _ _]
    nlinarith [sq_nonneg (Canonical.HardShift.ratio k)]
  have h (s : ℝ) (hs : |s| = 1/2) :
      ‖s • z.2.val - s • direction k‖ ≤ Canonical.HardShift.ratio k := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, hs]
    linarith only [hnorm]
  fin_cases j
  · exact h (1/2) (by norm_num)
  · exact h (-1/2) (by norm_num)

private theorem travel_angle (P : Four) (hP : P ∈ futureCone) (v w : Space3) :
    ‖(travelLeg P v).2 - (travelLeg P w).2‖ ≤ 2 * P.1 * ‖v - w‖ := by
  have hm := invariantMass_pos_of_future P hP
  have he : ‖P.2‖ < P.1 := hP
  have hme := (travel_mass_bounds P hP).2
  rw [travelLeg_formula P hP v, travelLeg_formula P hP w]
  change ‖(invariantMass P • v + ((1/2 : ℝ) + ⟪P.2,v⟫_ℝ/(P.1 + invariantMass P)) • P.2) -
    (invariantMass P • w + ((1/2 : ℝ) + ⟪P.2,w⟫_ℝ/(P.1 + invariantMass P)) • P.2)‖ ≤ _
  rw [add_sub_add_comm, ← smul_sub, ← sub_smul, add_sub_add_left_eq_sub, ← sub_div,
    ← inner_sub_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm]
  calc
    _ ≤ P.1 * ‖v-w‖ + ‖v-w‖ * P.1 := add_le_add
      (mul_le_mul_of_nonneg_right hme (norm_nonneg _))
      (mul_le_mul (travel_inner_div_le P hP (v-w)) he.le (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem travel_same_spatial (P S : Four) (hP : P ∈ futureCone)
    (hS : S ∈ futureCone) (hspace : S.2 = P.2) (v : Space3) :
    ‖(travelLeg S v).2 - (travelLeg P v).2‖ ≤
      (|S.1-P.1| + 2*|invariantMass S-invariantMass P|) * ‖v‖ := by
  let a := P.1 + invariantMass P
  let b := S.1 + invariantMass S
  have ha : ‖P.2‖ < a := (show ‖P.2‖ < P.1 from hP).trans
    (lt_add_of_pos_right _ (invariantMass_pos_of_future P hP))
  have hb : ‖P.2‖ < b := by
    rw [← hspace]
    exact (show ‖S.2‖ < S.1 from hS).trans
      (lt_add_of_pos_right _ (invariantMass_pos_of_future S hS))
  have ha₀ := (norm_nonneg _).trans_lt ha
  have hb₀ := (norm_nonneg _).trans_lt hb
  have hden : ‖P.2‖ * ‖P.2‖ ≤ a*b := mul_le_mul ha.le hb.le (norm_nonneg _) ha₀.le
  let s := ⟪P.2,v⟫_ℝ
  have hfrac : |s/b - s/a| * ‖P.2‖ ≤ |a-b| * ‖v‖ := by
    rw [show s/b - s/a = s * (a-b) / (a*b) by field_simp [ha₀.ne', hb₀.ne']]
    rw [abs_div, abs_mul, abs_of_pos (mul_pos ha₀ hb₀), div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos ha₀ hb₀)]
    calc
      _ ≤ (‖P.2‖ * ‖v‖ * |a-b|) * ‖P.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)) (norm_nonneg _)
      _ = (‖P.2‖ * ‖P.2‖) * (|a-b| * ‖v‖) := by ring
      _ ≤ a*b * (|a-b| * ‖v‖) :=
        mul_le_mul_of_nonneg_right hden (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hab : |a-b| ≤ |S.1-P.1| + |invariantMass S-invariantMass P| := by
    rw [abs_sub_comm a b]
    change |S.1 + invariantMass S - (P.1 + invariantMass P)| ≤ _
    rw [add_sub_add_comm]
    exact abs_add_le _ _
  rw [travelLeg_formula S hS, travelLeg_formula P hP]
  change ‖(invariantMass S • v + ((1/2 : ℝ) + ⟪S.2,v⟫_ℝ/b) • S.2) -
    (invariantMass P • v + ((1/2 : ℝ) + s/a) • P.2)‖ ≤ _
  rw [hspace, add_sub_add_comm, ← sub_smul, ← sub_smul, add_sub_add_left_eq_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ |invariantMass S-invariantMass P| * ‖v‖ + |a-b| * ‖v‖ :=
      add_le_add le_rfl hfrac
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hab (norm_nonneg v)
      linarith only [hh, show (|S.1-P.1| + 2*|invariantMass S-invariantMass P|) * ‖v‖ =
        |invariantMass S-invariantMass P| * ‖v‖ +
          (|S.1-P.1| + |invariantMass S-invariantMass P|) * ‖v‖ by ring]

private theorem travel_same_spatial_mass (P S : Four) (hP : P ∈ futureCone)
    (hS : S ∈ futureCone) (hspace : S.2 = P.2) :
    |invariantMass S-invariantMass P| ≤
      ((S.1+P.1)/invariantMass P) * |S.1-P.1| := by
  have hm := invariantMass_pos_of_future P hP
  have hmS := invariantMass_pos_of_future S hS
  have he : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have heS : 0 < S.1 := (norm_nonneg _).trans_lt hS
  have hs : (invariantMass S-invariantMass P) * (invariantMass S+invariantMass P) =
      (S.1-P.1) * (S.1+P.1) := by
    have h := invariantMass_sq_of_future S hS
    rw [hspace] at h
    nlinarith only [h, invariantMass_sq_of_future P hP]
  have habs := congrArg abs hs
  rw [abs_mul, abs_mul, abs_of_pos (add_pos hmS hm), abs_of_pos (add_pos heS he)] at habs
  calc
    _ ≤ (|S.1-P.1| * (S.1+P.1)) / invariantMass P := (le_div_iff₀ hm).mpr
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmS.le) (abs_nonneg _)).trans_eq habs)
    _ = _ := by ring

private theorem travel_outgoing (k : Shell 3) (hP : total k ∈ futureCone)
    (hq : total k - nullVec (k 2) ∈ futureCone) (hn : ‖direction k‖ = 1) (j : Fin 2) :
    dist (travelLeg (total k) (opposite 1 (direction k) j)).2 (k j.castSucc) ≤
      12 * (energy k / Canonical.HardShift.mass k)^2 * radius k := by
  let P := total k
  let R := recoil k
  let m := invariantMass P
  let v := opposite 1 (direction k) j
  let F := rest P (nullVec (k 2))
  let d := F.1
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have he : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hR : R ∈ futureCone := rest_mem_cone hP hq
  have hPv : ‖-P.2‖ < P.1 := by simpa only [norm_neg] using (show ‖P.2‖ < P.1 from hP)
  have hF : d = ‖F.2‖ := boostTo_null_energy (P.1, -P.2) hPv (k 2)
  have hd : 0 ≤ d := hF.symm ▸ norm_nonneg F.2
  have hrecoil : R = (m, 0) - F := by
    change rest P (P - nullVec (k 2)) = (m, 0) - F
    rw [show rest P (P - nullVec (k 2)) = rest P P - F from
      (boostLinear (P.1, -P.2)).map_sub _ _, rest_totalMomentum P hP]
  have ht : R.1 = m - d := by rw [hrecoil]; rfl
  have hx : ‖R.2‖ = d := by rw [hrecoil, Prod.snd_sub, zero_sub, norm_neg, hF]
  have hrest := travel_recoil_rest R hR hd ht hx v (travel_opposite_norm hn j).le
  have hsmall : d ≤ 2 * (P.1/m) * radius k := by
    change (P.1 * radius k + ⟪-P.2,k 2⟫_ℝ) / invariantMass (P.1, -P.2) ≤ _
    rw [invariantMass_reverse]
    calc
      _ ≤ (P.1 * radius k + P.1 * radius k) / m := by
        apply div_le_div_of_nonneg_right _ hm.le
        apply add_le_add le_rfl
        exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_right (show ‖P.2‖ ≤ P.1 from hP.le) (norm_nonneg _)))
      _ = _ := by ring
  obtain ⟨n, hchart⟩ := exists_hardShiftTriple_eq hP hq
  have hdir : direction k = n.val :=
    hchart ▸ hardShiftTriple_direction hP hq n
  have hleg := hardShiftChart_hardLeg P (k 2) hP hq n j
  change hardShiftTriple (total k) (k 2) n j.castSucc = _ at hleg
  rw [hchart] at hleg
  change k j.castSucc = (boostTo P (boostTo R (restLeg R n.val j))).2 at hleg
  rw [← hdir, restLeg_eq_travelInput] at hleg
  change k j.castSucc = (boostTo P (travelLeg R v)).2 at hleg
  change dist (travelLeg P v).2 (k j.castSucc) ≤ _
  rw [dist_comm, dist_eq_norm, hleg]
  change ‖(boostTo P (travelLeg R v)).2 - (boostTo P (m • ((1/2 : ℝ), v))).2‖ ≤ _
  have hsub : boostTo P (travelLeg R v - m • ((1/2 : ℝ), v)) =
      boostTo P (travelLeg R v) - boostTo P (m • ((1/2 : ℝ), v)) :=
    (boostLinear P).map_sub _ _
  rw [← Prod.snd_sub, ← hsub]
  calc
    _ ≤ 3*(P.1/m) * ‖travelLeg R v - m • ((1/2 : ℝ), v)‖ :=
      travel_boost_spatial P hP _
    _ ≤ 3*(P.1/m) * (2*d) := mul_le_mul_of_nonneg_left hrest (by positivity)
    _ ≤ 3*(P.1/m) * (2*(2*(P.1/m)*radius k)) := by gcongr
    _ = _ := by change _ = 12 * (P.1/m)^2 * radius k; ring

private theorem travel_pointwise (c : Constants) {B : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass/2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (i : Fin 2) (z : Sample)
    (hz : activeSample k z) (j : Fin 2) :
    dist (incoming c k i z.1 z.2 j) (k j.castSucc) ≤
      32 * energy k * (scale c k)^3 := by
  let P := total k
  let S := shifted c k i z.1
  let e := energy k
  let m := Canonical.HardShift.mass k
  let r := radius k
  let v := opposite 1 (direction k) j
  let w := opposite 1 z.2.val j
  have hP : P ∈ futureCone := future_total_of_massShell hk
  have he : 0 < e := (norm_nonneg _).trans_lt hP
  have hmass : 0 < m := hk.2
  have hr : 0 ≤ r := norm_nonneg _
  obtain ⟨hmarked, hρ, hfuture⟩ := hardShiftMask_geometry c hB hb k hk hm
  obtain ⟨_, _, hwindow⟩ := travel_window c hB hb hk hm
  have hS : S ∈ futureCone := hardShift_cone_of_future (hfuture i z.1 hz.1)
  have hspace : S.2 = P.2 := rfl
  have hq := hardShiftMask_complement_cone c hB hb hk hm
  have hr₁ : r ≤ e := (div_lt_one he).mp hρ.2 |>.le
  have hx : 1 ≤ e/m := (le_div_iff₀ hmass).mpr (by
    rw [one_mul]
    change invariantMass P ≤ P.1
    exact (travel_mass_bounds P hP).2)
  have hx₂ : e/m ≤ (e/m)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 2)
  have hx₁ : 1 ≤ (e/m)^2 := hx.trans hx₂
  have hbudget : (e/m)^2 * r ≤ e * (scale c k)^3 := by
    calc
      _ = e * ((e/m)^2 * Canonical.HardShift.ratio k) := by
        change _ = e * ((e/m)^2 * (r/e))
        field_simp [he.ne', hmass.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hwindow he.le
  have hn := hmarked.2.2.1
  have hw : ‖w‖ = 1/2 := travel_opposite_norm (mem_sphere_zero_iff_norm.mp z.2.property) j
  have hδ : |S.1-e| ≤ (5/2) * r := hardShift_energy_displacement c k i hz.1.le
  have hSplus : (S.1+e)/m ≤ 5 * (e/m) := by
    have htime := (abs_le.mp hδ).2
    rw [show 5 * (e/m) = (5*e)/m by ring]
    exact div_le_div_of_nonneg_right (by linarith) hmass.le
  have hmassShift : |invariantMass S - m| ≤ 5*(e/m) * ((5/2)*r) :=
    (travel_same_spatial_mass P S hP hS hspace).trans
      (mul_le_mul hSplus hδ (abs_nonneg _) (by positivity))
  have hShift : dist (travelLeg S w).2 (travelLeg P w).2 ≤ 15 * (e/m)^2 * r := by
    rw [dist_eq_norm]
    apply (travel_same_spatial P S hP hS hspace w).trans
    rw [hw]
    calc
      _ ≤ ((5/2)*r + 2*(5*(e/m)*((5/2)*r))) * (1/2) := by
        change (|S.1-e| + 2*|invariantMass S-m|) * (1/2) ≤ _
        gcongr
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right hx₁ hr, mul_le_mul_of_nonneg_right hx₂ hr]
  have hAngle : dist (travelLeg P w).2 (travelLeg P v).2 ≤ 2 * (e/m)^2 * r := by
    rw [dist_eq_norm]
    calc
      _ ≤ 2 * e * ‖w-v‖ := travel_angle P hP w v
      _ ≤ 2 * e * Canonical.HardShift.ratio k := mul_le_mul_of_nonneg_left (travel_cap hn hρ.1.le hz j) (by positivity)
      _ = 2*r := by change 2*e*(r/e) = _; field_simp [he.ne']
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hx₁ hr]
  have hOut := travel_outgoing k hP hq hn j
  have hIn : incoming c k i z.1 z.2 j = (travelLeg S w).2 := by
    change (boostTo S (restLeg S z.2.val j)).2 = _
    rw [restLeg_eq_travelInput]
    rfl
  rw [hIn]
  calc
    _ ≤ (dist (travelLeg S w).2 (travelLeg P w).2 + dist (travelLeg P w).2 (travelLeg P v).2) +
        dist (travelLeg P v).2 (k j.castSucc) :=
      (dist_triangle _ (travelLeg P v).2 _).trans
        (add_le_add (dist_triangle _ (travelLeg P w).2 _) le_rfl)
    _ ≤ (15 * (e/m)^2 * r + 2 * (e/m)^2 * r) + 12 * (e/m)^2 * r :=
      add_le_add (add_le_add hShift hAngle) hOut
    _ ≤ 32 * ((e/m)^2 * r) := by nlinarith [mul_nonneg (sq_nonneg (e/m)) hr]
    _ ≤ _ := by
      rw [show 32 * energy k * (scale c k)^3 = 32 * (e * (scale c k)^3) by change 32 * e * (scale c k)^3 = _; ring]
      exact mul_le_mul_of_nonneg_left hbudget (by norm_num)

/-- The active hard legs travel by `o(a)` uniformly on the entire shift mask
when the total energy is at most `D * a`. -/
theorem softShift_travel (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k : Shell 3, massShell k →
      hardShiftMask c B (arguments k) ≠ 0 → energy k ≤ D*a →
      ∀ i : Fin 2, ∀ z : Sample, activeSample k z →
        ∀ j : Fin 2, dist (incoming c k i z.1 z.2 j) (k j.castSucc) ≤ ε*a := by
  have hc := hardShift_mass_pos c
  let δ := ε / (32*D)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos hδ hc) hD)]
    with a ha k hk hm he i z hz j
  have ha' : D*a ≤ δ*c.mass := by
    have h := (lt_div_iff₀ hD).mp ha.2
    linarith only [h]
  have hs : scale c k ≤ δ := (div_le_iff₀ hc).mpr (he.trans ha')
  obtain ⟨hs₀, hs₁, _⟩ := travel_window c hB hb hk hm
  have hp : (scale c k)^3 ≤ δ := (by
    simpa only [pow_one] using pow_le_pow_of_le_one hs₀ hs₁ (by decide : 1 ≤ 3) :
    (scale c k)^3 ≤ scale c k).trans hs
  calc
    _ ≤ 32 * energy k * (scale c k)^3 := travel_pointwise c hB hb hk hm i z hz j
    _ ≤ 32 * (D*a) * δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hp (pow_nonneg hs₀ 3)
        (mul_nonneg (by norm_num) (mul_nonneg hD.le ha.1.le))
    _ = _ := by dsimp only [δ]; field_simp

end QG.Scalar.Scattering
