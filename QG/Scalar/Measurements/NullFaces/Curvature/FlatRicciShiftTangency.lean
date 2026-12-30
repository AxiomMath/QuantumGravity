import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows

/-! Tangency under radial differentiation of the unit-screen shift. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceAxisExpansion flatFaceMetricBilinear flatFaceMetricBilinear_apply
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatFaceClockVector flatFaceUnitAngular from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private flatRicci_screen flatRicci_screen_apply from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_row_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatRicci_shift_normal {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Metric4) (a : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i * flatRicciShift D v i (a,n)) = 0 := by
  let S := flatRicci_screen 1 n
  let A := (flatFaceMetricBilinear (v (radialMap D.q a n)) flatFaceClockVector).comp S
  have hA (i : Axis) : flatRicciShift D v i (a,n) = -A (axis i) := by
    simp only [flatRicciShift,A,ContinuousLinearMap.comp_apply,flatFaceMetricBilinear_apply,S,
      flatRicci_screen_apply,one_smul,flatFaceUnitAngular]
  have hS : S n = 0 := by
    simp [S,flatRicci_screen_apply,hn]
  simp only [hA,mul_neg,Finset.sum_neg_distrib]
  simp_rw [← smul_eq_mul,← map_smul,← map_sum,flatFaceAxisExpansion]
  simp [A,hS]

/-- Both physical shift fluxes remain tangential on the same unit sphere. -/
theorem flatRicci_shiftFluxes_normal {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Metric4) {r : ℝ} {n : Space3} (hn : ‖n‖ = 1)
    (hp : (0,r) ∈ D.patch)
    (hv : ∀ᶠ s in 𝓝 r, ContDiffAt ℝ 2 v (radialMap D.q (0,s) n)) :
    (∑ i : Axis, n i * flatRicciMixedFlux D v r i n) = 0 ∧
      (∑ i : Axis, n i * flatRicciTraceFlux D v r i n) = 0 := by
  let m := flatRicciShift D v
  let m₁ (i : Axis) := flatRicciCutDerivative (m i)
  let m₂ (i : Axis) := flatRicciCutDerivative (m₁ i)
  have hPatch : ∀ᶠ s : ℝ in 𝓝 r, (0,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually (D.chart.1.mem_nhds hp)
  have hm {s : ℝ} (hs : (0,s) ∈ D.patch)
      (hvs : ContDiffAt ℝ 2 v (radialMap D.q (0,s) n)) (i : Axis) :
      ContDiffAt ℝ 2 (m i) ((0,s),n) := (flatRicci_row_contDiffAt D v hs hvs).2.2 i
  have h0 (s : ℝ) : (∑ i : Axis, n i * m i ((0,s),n)) = 0 := flatRicci_shift_normal D v (0,s) hn
  have h1 (s : ℝ) (hs : (0,s) ∈ D.patch) (hvs : ContDiffAt ℝ 2 v (radialMap D.q (0,s) n)) :
      (∑ i : Axis, n i * m₁ i ((0,s),n)) = 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (flatRicci_cutDerivative_hasDerivAt ((hm hs hvs i).differentiableAt two_ne_zero)).const_mul (n i)
    exact h.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (.of_forall h0))
  have h2 : (∑ i : Axis, n i * m₂ i ((0,r),n)) = 0 := by
    have hD (i : Axis) : DifferentiableAt ℝ (m₁ i) ((0,r),n) :=
      (((hm hp hv.self_of_nhds i).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (flatRicci_cutDerivative_hasDerivAt (hD i)).const_mul (n i)
    refine h.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hPatch,hv] with s hs hvs
    exact h1 s hs hvs
  have hM (a b c : ℝ) :
      (∑ i : Axis, n i * (a*m₂ i ((0,r),n)+b*m₁ i ((0,r),n)+c*m i ((0,r),n))) = 0 := by
    calc
      _ = a*(∑ i : Axis, n i * m₂ i ((0,r),n)) + b*(∑ i : Axis, n i * m₁ i ((0,r),n)) +
          c*(∑ i : Axis, n i * m i ((0,r),n)) := by
        rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2,h1 r hp hv.self_of_nhds,h0]; ring
  constructor
  · convert hM (r^3) (2*r^2) (-2*r) using 2
    change _ * (_ + _ - _) = _
    ring
  · convert hM 0 r 3 using 2
    change _ * (_ + _) = _
    ring

end QG.Scalar.Laboratory
