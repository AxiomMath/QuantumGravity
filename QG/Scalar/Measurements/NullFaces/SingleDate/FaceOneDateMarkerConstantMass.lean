import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerRadialConvolution
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumTrace

/-! Exact constant mass of the original three-leg normalization near
zero total momentum, by two radial convolutions. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel hiding axis
open QG.ScalarModel.BH
open scoped Convolution Interval Topology ContDiff

namespace QG.Scalar.Laboratory

open private axis axis_norm rotate_axis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSpatial
open private convolution_isometry from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumTrace
open private markerWidth markerWidth_pos marker_zero from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker
open private markerSquare markerSquare_compact markerRadial_smooth marker_zero_inner
  baseBump_contDiff from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
private theorem radial_weight_interval {F : ℝ → ℝ} {l u A B : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hF : ∀ t, t ∉ Icc l u → F t = 0) (hA : A ≤ l) (hB : u ≤ B) :
    (∫ v in A..B, v * F v) = ∫ v in Ioi (0 : ℝ), v * F v := by
  have hAB := hA.trans (hlu.trans hB)
  rw [intervalIntegral.integral_of_le hAB, ← integral_Icc_eq_integral_Ioc]
  have h₁ : (∫ v in Icc A B, v * F v) = ∫ v in Icc l u, v * F v :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc hA hB) (fun v hv => by rw [hF v hv.2, mul_zero])
  have h₂ : (∫ v in Ioi (0 : ℝ), v * F v) = ∫ v in Icc l u, v * F v :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hv => hl.trans_le hv.1) (fun v hv => by rw [hF v hv.2, mul_zero])
  exact h₁.trans h₂.symm

/-- The triple convolution of a continuous radial weight concentrated
in `[l,u]` is exactly constant on the ball of radius `δ` whenever
`u + δ ≤ 2*l` and the ball lies inside the annulus. The measure is
three-dimensional Lebesgue on each convolution variable. -/
theorem oneDate_radial_triple_const {F : ℝ → ℝ} (hc : Continuous F) {l u δ : ℝ}
    (hlu : l ≤ u) (hδ : 0 < δ) (hδl : δ < l) (hThin : u + δ ≤ 2*l)
    (hF : ∀ t, t ∉ Icc l u → F t = 0) (q : Space3) (hq : ‖q‖ ≤ δ) :
    let f := fun x : Space3 => F ‖x‖
    (f ⋆ (f ⋆ f)) q = 8 * Real.pi ^ 2 * (∫ r in Ioi (0 : ℝ), r * F r) ^ 3 := by
  dsimp only
  let f := fun x : Space3 => F ‖x‖
  let I := ∫ r in Ioi (0 : ℝ), r * F r
  let C := 2 * Real.pi * I ^ 2
  have hl : 0 < l := hδ.trans hδl
  have hfc : Continuous f := hc.comp continuous_norm
  have hfs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) u)
    intro y hy
    by_contra! ho
    have hn : u < ‖y‖ := by simpa using ho
    exact hy (hF _ (fun h => hn.not_ge h.2))
  have hfi := hfc.integrable_of_hasCompactSupport (μ := volume) hfs
  have hInt {g : Space3 → ℝ} (hg : Continuous g) (z : Space3) :
      Integrable (fun y => f y * g (z - y)) := by
    exact (hfs.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hfi.locallyIntegrable hg z).congr (.of_forall (fun _ => rfl))
  have hInner : Continuous (f ⋆ f) := hfs.continuous_convolution_right _ hfi.locallyIntegrable hfc
  have hInnerValue (x : Space3) (hx : ‖x‖ ∈ Icc (l-δ) (u+δ)) :
      (f ⋆ f) x = C / ‖x‖ := by
    have hX : 0 < ‖x‖ := (sub_pos.mpr hδl).trans_le hx.1
    rw [convolution_lsmul]
    change (∫ y : Space3, F ‖y‖ * F ‖x-y‖) = C / ‖x‖
    rw [oneDate_radial_convolution F F hc (norm_pos_iff.mp hX) (hInt hfc x)]
    have hIntegral : (∫ r in Ioi (0 : ℝ), r * F r *
        (∫ v in |r - ‖x‖|..r + ‖x‖, v * F v)) = I * I := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      dsimp only
      by_cases hr : r ∈ Icc l u
      · rw [radial_weight_interval (A := |r - ‖x‖|) (B := r + ‖x‖) hl hlu hF
          (abs_le.mpr ⟨by linarith [hr.1, hx.2], by linarith [hr.2, hx.1]⟩)
          (by linarith [hr.1, hx.1])]
      · simp only [hF r hr, mul_zero, zero_mul]
    rw [hIntegral]
    dsimp only [C]
    ring
  let G : ℝ → ℝ := fun s => (f ⋆ f) (s • axis)
  have hGc : Continuous G := hInner.comp (by fun_prop)
  have hG (x : Space3) : (f ⋆ f) x = G ‖x‖ := by
    obtain ⟨U, hU⟩ := rotate_axis x
    change (f ⋆ f) x = (f ⋆ f) (‖x‖ • axis)
    conv_lhs => rw [← hU]
    exact convolution_isometry U (fun y => congrArg F (U.norm_map y))
      (fun y => congrArg F (U.norm_map y)) _
  have hGValue (v : ℝ) (hv : v ∈ Icc (l-δ) (u+δ)) : G v = C / v := by
    have hV : 0 < v := (sub_pos.mpr hδl).trans_le hv.1
    have hNorm : ‖v • axis‖ = v := by rw [norm_smul, Real.norm_of_nonneg hV.le, axis_norm, mul_one]
    exact (hInnerValue (v • axis) (hNorm.symm ▸ hv)).trans (by rw [hNorm])
  have hNonzero (q : Space3) (hqn : q ≠ 0) (hqd : ‖q‖ ≤ δ) :
      (f ⋆ (f ⋆ f)) q = 8 * Real.pi ^ 2 * I ^ 3 := by
    let s := ‖q‖
    have hs : 0 < s := norm_pos_iff.mpr hqn
    rw [convolution_lsmul]
    simp_rw [smul_eq_mul, hG]
    change (∫ y : Space3, F ‖y‖ * G ‖q-y‖) = _
    have hIg : Integrable (fun y : Space3 => F ‖y‖ * G ‖q-y‖) :=
      (hInt hInner q).congr (.of_forall (fun y => congrArg (f y * ·) (hG (q-y))))
    rw [oneDate_radial_convolution F G hGc hqn hIg]
    have hIntegral : (∫ r in Ioi (0 : ℝ), r * F r *
        (∫ v in |r - s|..r + s, v * G v)) = I * (2 * s * C) := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      dsimp only
      by_cases hr : r ∈ Icc l u
      · have hsr : s ≤ r := hqd.trans (hδl.le.trans hr.1)
        rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
        have hVal (v : ℝ) (hv : v ∈ uIcc (r-s) (r+s)) : v * G v = C := by
          rw [uIcc_of_le (by linarith)] at hv
          have hv' : v ∈ Icc (l-δ) (u+δ) := ⟨by linarith [hr.1, hv.1], by linarith [hr.2, hv.2]⟩
          rw [hGValue v hv']
          field_simp [(show 0 < v by linarith [hv'.1]).ne']
        rw [intervalIntegral.integral_congr hVal, intervalIntegral.integral_const, smul_eq_mul]
        ring
      · simp only [hF r hr, mul_zero, zero_mul]
    rw [hIntegral]
    change (2 * Real.pi / s) * (I * (2 * s * C)) = _
    dsimp only [C]
    field_simp [hs.ne']
    ring
  change (f ⋆ (f ⋆ f)) q = 8 * Real.pi ^ 2 * I ^ 3
  by_cases hqn : q = 0
  · subst q
    have hOuter : Continuous (f ⋆ (f ⋆ f)) :=
      (hfs.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfs).continuous_convolution_right
        _ hfi.locallyIntegrable hInner
    have hC : Continuous (fun t : ℝ => (f ⋆ (f ⋆ f)) (t • axis)) := hOuter.comp (by fun_prop)
    have hEq : (fun t : ℝ => (f ⋆ (f ⋆ f)) (t • axis)) =ᶠ[𝓝[>] 0] fun _ =>
        8 * Real.pi ^ 2 * I ^ 3 := by
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        (Iio_mem_nhds hδ)] with t ht hlt
      have ht' : 0 < t := ht
      have hnorm : ‖t • axis‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht'.le, axis_norm, mul_one]
      exact hNonzero _ (norm_pos_iff.mp (hnorm.symm ▸ ht')) (hnorm.symm ▸ hlt.le)
    simpa only [zero_smul] using tendsto_nhds_unique_of_eventuallyEq
      (hC.continuousAt.continuousWithinAt : ContinuousWithinAt _ (Ioi (0 : ℝ)) 0) tendsto_const_nhds hEq
  · exact hNonzero q hqn hq

private theorem markerWidth_le_twentieth {a : ℝ} (ha : 1 ≤ a) :
    markerWidth a ≤ a ^ (-1 / 2 : ℝ) / 20 := by
  rw [markerWidth, mul_inv_rev, ← Real.rpow_neg (zero_le_one.trans ha), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)) (by norm_num)

private theorem markerWeight_support {a : ℝ} (ha : 0 < a) {r : ℝ}
    (hr : r ∉ Icc (a ^ (-1 / 2 : ℝ) - markerWidth a) (a ^ (-1 / 2 : ℝ) + markerWidth a)) :
    Body.marker a false r ^ 2 = 0 := by
  by_cases hlt : r < a ^ (-1 / 2 : ℝ) - markerWidth a
  · rw [marker_zero_inner ha hlt.le, zero_pow (by decide)]
  · have hgt : a ^ (-1 / 2 : ℝ) + markerWidth a < r := lt_of_not_ge (fun he => hr ⟨le_of_not_gt hlt, he⟩)
    rw [marker_zero ha hgt.le, zero_pow (by decide)]

/-- The actual copy-false three-scalar fibre mass is constant throughout
one original marker half-width around zero total momentum. -/
theorem oneDateMarkerMass_exact {a : ℝ} (ha : 1 ≤ a) {q : Space3}
    (hq : ‖q‖ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    oneDateMarkerMass a q =
      8 * Real.pi ^ 2 * (∫ v in Ioi (0 : ℝ), v * Body.marker a false v ^ 2) ^ 3 := by
  let r := a ^ (-1 / 2 : ℝ)
  let w := markerWidth a
  let F (v : ℝ) := Body.marker a false v ^ 2
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hw : 0 < w := markerWidth_pos hp
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hw' : w ≤ r / 20 := markerWidth_le_twentieth ha
  have hF : Continuous F := by
    unfold F Body.marker
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    exact (baseBump_contDiff.continuous.comp (by fun_prop)).pow 2
  have hConst := oneDate_radial_triple_const hF (l := r - w) (u := r + w) (δ := w)
    (by linarith) hw (by linarith) (by linarith) (fun _ hv => markerWeight_support hp hv)
  rw [oneDateMarkerMass_convolution hp]
  exact hConst q hq

theorem oneDateMarkerMass_eq_zeroFibre {a : ℝ} (ha : 1 ≤ a) {q : Space3}
    (hq : ‖q‖ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) : oneDateMarkerMass a q = oneDateMarkerMass a 0 :=
  (oneDateMarkerMass_exact ha hq).trans ((oneDateMarkerMass_exact (q := 0) ha
    (by rw [norm_zero]; exact (markerWidth_pos (zero_lt_one.trans_le ha)).le)).symm)

private theorem marker_inner_weight_lower {a r : ℝ} (ha : 0 < a)
    (hr : |r - a ^ (-1 / 2 : ℝ)| ≤ markerWidth a / 2) :
    Real.exp (-(4 / 3 : ℝ)) ≤ Body.marker a false r := by
  let D := 20 * a ^ (3 / 4 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hArg : |D * (r - a ^ (-1 / 2 : ℝ))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hD, ← le_div_iff₀' hD]
    change _ ≤ (1 / 2) / D
    simpa only [markerWidth, D, div_eq_mul_inv, one_mul, mul_comm] using hr
  let u := D * (r - a ^ (-1 / 2 : ℝ))
  change |u| ≤ 1 / 2 at hArg
  have hLt : |u| < 1 := hArg.trans_lt (by norm_num)
  have hSq : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hArg _
  have hDen : 0 < 1 - u ^ 2 := by linarith
  unfold Body.marker
  simp only [Bool.false_eq_true, ite_false, sub_zero]
  change Real.exp (-(4 / 3 : ℝ)) ≤ baseBump u
  rw [baseBump, ite_eq_left hLt, Real.exp_le_exp, ← one_div]
  calc
    -(4 / 3 : ℝ) ≤ (-1 : ℝ) / (1 - u ^ 2) :=
      (le_div_iff₀ hDen).mpr (by nlinarith [hSq])
    _ = -(1 / (1 - u ^ 2)) := neg_div _ _

/-- The scalar radial moment controlling the exact mass has a uniform
lower bound proportional to annulus radius times half-width. -/
theorem oneDateMarkerRadialMoment_lower {a : ℝ} (ha : 1 ≤ a) :
    (Real.exp (-(4 / 3 : ℝ))) ^ 2 * (a ^ (-1 / 2 : ℝ) / 2) * markerWidth a ≤
      ∫ v in Ioi (0 : ℝ), v * Body.marker a false v ^ 2 := by
  let r := a ^ (-1 / 2 : ℝ)
  let w := markerWidth a
  let F (v : ℝ) := v * Body.marker a false v ^ 2
  let J := Icc (r - w/2) (r + w/2)
  let B := (Real.exp (-(4 / 3 : ℝ))) ^ 2 * (r / 2)
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hw : 0 < w := markerWidth_pos hp
  have hw' : w ≤ r / 20 := markerWidth_le_twentieth ha
  have hFc : Continuous F := by
    unfold F Body.marker
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    exact continuous_id.mul ((baseBump_contDiff.continuous.comp (by fun_prop)).pow 2)
  have hFs : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := r-w) (b := r+w))
    intro v hv
    by_contra! hn
    exact hv (by dsimp only [F]; rw [markerWeight_support hp hn, mul_zero])
  have hFi : Integrable F volume := hFc.integrable_of_hasCompactSupport hFs
  have hJ : MeasurableSet J := measurableSet_Icc
  have hb (v : ℝ) (hv : v ∈ J) : B ≤ F v := by
    have hNear : |v - r| ≤ w/2 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hBump := marker_inner_weight_lower hp hNear
    have hBumpSq := pow_le_pow_left₀ (Real.exp_pos (-(4 / 3 : ℝ))).le hBump 2
    dsimp only [B, F]
    rw [mul_comm ((Real.exp (-(4 / 3 : ℝ))) ^ 2)]
    exact mul_le_mul (show r / 2 ≤ v by linarith [hv.1]) hBumpSq (sq_nonneg _) (by linarith [hv.1])
  have hMon : (∫ _ in J, B) ≤ ∫ v in J, F v :=
    setIntegral_mono_on (integrableOn_const (by simp [J])) hFi.integrableOn hJ hb
  have hPart : (∫ v in J, F v) ≤ ∫ v in Ioi (0 : ℝ), F v :=
    setIntegral_mono_set hFi.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => mul_nonneg hv.le (sq_nonneg _)))
      (Eventually.of_forall (fun v hv => by exact show 0 < v by linarith [hv.1]))
  rw [setIntegral_const, smul_eq_mul] at hMon
  change volume.real (Icc (r-w/2) (r+w/2)) * B ≤ _ at hMon
  rw [Real.volume_real_Icc_of_le (by linarith), show r + w / 2 - (r - w / 2) = w by ring, mul_comm] at hMon
  exact hMon.trans hPart

end QG.Scalar.Laboratory
