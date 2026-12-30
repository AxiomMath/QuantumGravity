import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularAcceleration
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMatchedScreen
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalOde

/-! The optical derivative of the physical screen before curvature simplification. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private exists_unitCurve from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky
open private screenVariation_contract_of_supported from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMatchedScreen

private theorem screenAxis_tangent (n : Space3) (hn : ‖n‖ = 1) (i : Axis) :
    ⟪n, screenAxis n i⟫_ℝ = 0 := by
  simp [screenAxis, inner_sub_right, real_inner_smul_right, axis,
    EuclideanSpace.inner_single_right, hn]

private def angularDisplacementCoordinate (U : ℝ → Rays) (n X : Space3) (l : Axis) (t : ℝ) : ℝ :=
  (fderiv ℝ (fun v => rayDisplacement U (v,t)) n X).2 l

private theorem angularDisplacementCoordinate_contDiffAt
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Angle) (i l : Axis)
    {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ContDiffAt ℝ m (angularDisplacementCoordinate U n.val (screenAxis n.val i) l) r := by
  have hn : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num
  exact (QG.Scalar.Geometry.Gauge.coordinate l.succ).contDiff.contDiffAt.comp r
    (matchedSky_angularDisplacement_contDiffAt hU hn hr (screenAxis n.val i) m)

private theorem angularDisplacementCoordinate_deriv2
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Angle) (i l : Axis)
    {r : ℝ} (hr : 0 < r) :
    let p : Four := (2 * I.center-r,r • n.val)
    let K : Four := (-1,n.val)
    HasDerivAt (deriv (angularDisplacementCoordinate U n.val (screenAxis n.val i) l))
      (freeAngularAcceleration c z p K n.val (screenAxis n.val i) r l) r := by
  intro p K
  have hUnit := mem_sphere_zero_iff_norm.mp n.property
  have hn : 0 < ‖n.val‖ := by rw [hUnit]; norm_num
  obtain ⟨γ,hγ,hγ₀,hγ',hγUnit⟩ := exists_unitCurve hUnit (screenAxis_tangent n.val hUnit i)
  have hAcc := matchedSky_spatialAcceleration_hasDerivAt_angle hz hU hr hγ'
    (Eventually.of_forall hγUnit) l
  dsimp only at hAcc
  rw [hγ₀] at hAcc
  have he := matchedSky_fderivAngularAcceleration_coordinate hU hγ.contDiffAt hγ₀ hγ' hn hr l
  have hd₀ := angularDisplacementCoordinate_contDiffAt hU n i l hr 2
  have hd₁ : ContDiffAt ℝ 1 (fderiv ℝ (angularDisplacementCoordinate U n.val (screenAxis n.val i) l)) r :=
    hd₀.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (deriv (angularDisplacementCoordinate U n.val (screenAxis n.val i) l)) r := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hd₁.clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
  exact hd.hasDerivAt.congr_deriv (he.trans hAcc.deriv)

/-- At each positive affine radius the matched, normalized screen has a
second weighted derivative obtained from the original free metric and
the angular derivative of its actual geodesic acceleration. -/
theorem matchedSky_screenOpticalDerivative
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Angle) {S : Mat3}
    (hS : Sᵀ = S) (hPS : Project n.val * S = S) (hSP : S * Project n.val = S)
    (hTr : dot3 (Project n.val) S = 0) {r : ℝ} (hr : 0 < r) :
    let p : Four := (2 * I.center-r,r • n.val)
    let K : Four := (-1,n.val)
    let h := fun i l x => freeMetricEntry c z x i l
    let σ := fun t => dot3 (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a) n.val t) 0) S
    HasDerivAt (fun t => t^2 * deriv σ t)
      (r^2 * (∑ i : Axis, ∑ l : Axis, S i l *
        fderiv ℝ (fun x => fderiv ℝ (h i l) x K) p K) +
        2 * r * (∑ i : Axis, ∑ l : Axis, S i l *
          (fderiv ℝ (h i l) p K + freeAngularAcceleration c z p K n.val (screenAxis n.val i) r l))) r := by
  intro p K h σ
  let P (t : ℝ) : Four := (2 * I.center-t,t • n.val)
  let B (i l : Axis) (t : ℝ) := angularDisplacementCoordinate U n.val (screenAxis n.val i) l t
  let q (t : ℝ) := ∑ i : Axis, ∑ l : Axis, S i l * h i l (P t)
  let q₁ (t : ℝ) := ∑ i : Axis, ∑ l : Axis, S i l * fderiv ℝ (h i l) (P t) K
  let q₂ (t : ℝ) := ∑ i : Axis, ∑ l : Axis, S i l *
    fderiv ℝ (fun x => fderiv ℝ (h i l) x K) (P t) K
  let j (t : ℝ) := ∑ i : Axis, ∑ l : Axis, S i l * B i l t
  let j₁ (t : ℝ) := ∑ i : Axis, ∑ l : Axis, S i l * deriv (B i l) t
  let j₂ (t : ℝ) := ∑ i : Axis, ∑ l : Axis, S i l *
    freeAngularAcceleration c z (P t) K n.val (screenAxis n.val i) t l
  have hP (t : ℝ) : HasDerivAt P K t :=
    ((hasDerivAt_const t _).sub (hasDerivAt_id' t)).prodMk ((hasDerivAt_id' t).smul_const n.val)
    |>.congr_deriv (by simp [K])
  have hq (t : ℝ) (_ : 0 < t) : HasDerivAt q (q₁ t) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro l _
    exact (((freeMetricEntry_contDiff c hz i l 1).differentiable one_ne_zero (P t)).hasFDerivAt
      |>.comp_hasDerivAt t (hP t)).const_mul (S i l)
  have hq₁ : HasDerivAt q₁ (q₂ r) r := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro l _
    have hD : ContDiff ℝ 1 (fderiv ℝ (h i l)) :=
      (freeMetricEntry_contDiff c hz i l 2).fderiv_right (by norm_num)
    exact ((((hD.clm_apply contDiff_const).differentiable one_ne_zero (P r)).hasFDerivAt
      |>.comp_hasDerivAt r (hP r))).const_mul (S i l)
  have hj (t : ℝ) (ht : 0 < t) : HasDerivAt j (j₁ t) t := by
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ =>
      ((angularDisplacementCoordinate_contDiffAt hU n i l ht 1).differentiableAt
        one_ne_zero).hasDerivAt.const_mul (S i l)
  have hj₁ : HasDerivAt j₁ (j₂ r) r :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ =>
      (angularDisplacementCoordinate_deriv2 hz hU n i l hr).const_mul (S i l)
  have he (t : ℝ) (ht : 0 < t) : σ t = q t + 2 * j t / t := by
    dsimp only [σ]
    rw [matchedSky_shapeVariation_dot hz hU n ht hTr,
      screenVariation_contract_of_supported c I z U n t hS hPS hSP]
    dsimp only [h, q, j, B, P, angularDisplacementCoordinate, dot3, Matrix.of_apply]
    simp_rw [mul_comm (S _ _)]
    field_simp [ht.ne']
  have hWeighted : (fun t => t^2 * deriv σ t) =ᶠ[𝓝 r]
      fun t => t^2 * deriv (fun u => q u + 2 * j u / u) t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have he' : σ =ᶠ[𝓝 t] fun u => q u + 2 * j u / u := by
      filter_upwards [Ioi_mem_nhds (show 0 < t from ht)] with u hu
      exact he u hu
    rw [he'.deriv_eq]
  apply ((normalizedScreen_opticalDerivative hr hq hj hq₁ hj₁).congr_of_eventuallyEq hWeighted).congr_deriv
  simp only [q₁, q₂, j₂, ← Finset.sum_add_distrib, mul_add]
  rfl


end QG.Scalar.Laboratory
