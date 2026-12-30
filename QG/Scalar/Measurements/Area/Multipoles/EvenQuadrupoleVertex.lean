import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleScreenOde

/-! Continuity of the angular first variation up to the original marked tip. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private exists_unitCurve from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky
open private screenAxis_tangent from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleScreenOde

private def rayCap (b : ℝ) : Set (Space3 × ℝ) :=
  {n : Space3 | 0 < ‖n‖} ×ˢ Icc 0 b

private theorem rayCap_uniqueDiff {b : ℝ} (hb : 0 < b) : UniqueDiffOn ℝ (rayCap b) :=
  (isOpen_lt continuous_const continuous_norm).uniqueDiffOn.prod (uniqueDiffOn_Icc hb)

private theorem rayDisplacement_contDiffOn_cap
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ContDiffOn ℝ m (rayDisplacement U) (rayCap b) := by
  obtain ⟨E,_,screen,hSky⟩ := hU.2.1
  obtain ⟨ε,hε,hSmooth,_⟩ := hSky b hb
  let S := Ioo (-ε) ε
  let D := S ×ˢ rayCap b
  let U₀ (p : ℝ × Space3 × ℝ) := U p.1 p.2.1 p.2.2
  let V (q : Space3 × ℝ) : ℝ × Space3 × ℝ := (0,q)
  have hDiff : UniqueDiffOn ℝ D := isOpen_Ioo.uniqueDiffOn.prod (rayCap_uniqueDiff hb)
  have hSmoothU : ContDiffOn ℝ (m + 1 : ℕ) U₀ D := (hSmooth (m+1)).2.1
  have hV : MapsTo V (rayCap b) D := fun _ hq => ⟨⟨neg_lt_zero.mpr hε,hε⟩,hq⟩
  have hVc : ContDiff ℝ m V := contDiff_const.prodMk contDiff_id
  have hD : ContDiffOn ℝ m (fderivWithin ℝ U₀ D) D :=
    hSmoothU.fderivWithin hDiff (by simp)
  apply ((hD.comp hVc.contDiffOn hV).clm_apply contDiffOn_const).congr
  intro q hq
  have hU₀ := (hSmoothU.differentiableOn (by simp) (V q) (hV hq)).hasFDerivWithinAt
  have hLine := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, (a,q) ∈ D := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with a ha
    exact ⟨ha,hq⟩
  exact (hU₀.comp_hasDerivAt (0 : ℝ) hLine hNear).deriv

private theorem angularDisplacement_on_cap
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {b : ℝ} (hb : 0 < b) {q : Space3 × ℝ} (hq : q ∈ rayCap b) :
    HasFDerivAt (fun n => rayDisplacement U (n,q.2))
      ((fderivWithin ℝ (rayDisplacement U) (rayCap b) q).comp
        ((ContinuousLinearMap.id ℝ Space3).prod 0)) q.1 := by
  have hD := ((rayDisplacement_contDiffOn_cap hU hb 1).differentiableOn one_ne_zero
    q hq).hasFDerivWithinAt
  have hLine : HasFDerivAt (fun n : Space3 => (n,q.2))
      ((ContinuousLinearMap.id ℝ Space3).prod 0) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hNear : ∀ᶠ n : Space3 in 𝓝 q.1, (n,q.2) ∈ rayCap b := by
    have hN : {n : Space3 | 0 < ‖n‖} ∈ 𝓝 q.1 :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hq.1
    filter_upwards [hN] with v hv
    exact ⟨hv,hq.2⟩
  exact hD.comp_hasFDerivAt q.1 hLine hNear

/-- The angular displacement read is continuous on a truncated cap,
including its value at the tip. -/
theorem matchedSky_screenDisplacement_continuousOn_cap
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {b : ℝ} (hb : 0 < b) (i : Axis) :
    ContinuousOn (fun q : Space3 × ℝ =>
      fderiv ℝ (fun n => rayDisplacement U (n,q.2)) q.1 (screenAxis q.1 i)) (rayCap b) := by
  have hAxis : Continuous (fun q : Space3 × ℝ => ((screenAxis q.1 i,0) : Space3 × ℝ)) := by
    unfold screenAxis
    exact (continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      continuous_fst).smul continuous_fst)).prodMk continuous_const
  have hJ := (rayDisplacement_contDiffOn_cap hU hb 1).continuousOn_fderivWithin
    (rayCap_uniqueDiff hb) le_rfl
  apply (hJ.clm_apply hAxis.continuousOn).congr
  intro q hq
  exact congrArg (fun A : Space3 →L[ℝ] Four => A (screenAxis q.1 i))
    (angularDisplacement_on_cap hU hb hq).fderiv

private theorem rayDisplacement_tip_eq_zero {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : ‖n‖ = 1) :
    rayDisplacement U (n,0) = 0 := by
  obtain ⟨E,_,screen,hSky⟩ := hU.2.1
  obtain ⟨ε,hε,_,hMatch⟩ := hSky 1 zero_lt_one
  unfold rayDisplacement
  have he : (fun a => U a n 0) =ᶠ[𝓝 (0 : ℝ)] (fun _ => ((2 * I.center,0) : Four)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with a ha
    exact ((hMatch a ha).2.2 n hn).1
  rw [he.deriv_eq, deriv_const]

/-- Angular variation in a tangent direction is zero at the common tip. -/
theorem matchedSky_screenDisplacement_tip_eq_zero
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) (i : Axis) :
    fderiv ℝ (fun m => rayDisplacement U (m,0)) n.val (screenAxis n.val i) = 0 := by
  have hUnit := mem_sphere_zero_iff_norm.mp n.property
  have hn : 0 < ‖n.val‖ := by rw [hUnit]; norm_num
  have hCap : (n.val,0) ∈ rayCap 1 := ⟨hn,⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨γ,_,hγ₀,hγ',hγUnit⟩ := exists_unitCurve hUnit (screenAxis_tangent n.val hUnit i)
  have hJ := (angularDisplacement_on_cap hU zero_lt_one hCap).differentiableAt
  have hd : HasDerivAt (fun t => rayDisplacement U (γ t,0))
      (fderiv ℝ (fun m => rayDisplacement U (m,0)) n.val (screenAxis n.val i)) 0 := by
    rw [← hγ₀] at hJ ⊢
    exact hJ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa only [hγ₀] using hγ')
  have hZero : (fun t => rayDisplacement U (γ t,0)) = fun _ => 0 := by
    funext t
    exact rayDisplacement_tip_eq_zero hU (hγUnit t)
  rw [hZero] at hd
  simpa only [deriv_const] using hd.deriv.symm


end QG.Scalar.Laboratory
