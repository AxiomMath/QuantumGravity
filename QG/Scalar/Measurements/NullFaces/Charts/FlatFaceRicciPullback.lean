import QG.Scalar.Fields.Peierls.MetricWaveVariation
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments

/-! Transfer of the coordinate Ricci variation through a fixed smooth chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry (pullMetric_smoothAt ricci_pullback_on)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem flatFace_pullMetric_affine (u : Four → Four) (g m : Metric4) (s : ℝ) :
    pullMetric u (affineMetric g m s) = affineMetric (pullMetric u g) (pullMetric u m) s := by
  funext q
  simp only [pullMetric,affineMetric,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- The canonical linearized Ricci tensor transforms through any fixed
regular chart, with the background metric and its variation pulled back
by the same Jacobian. -/
theorem flatFaceRicciVariation_pullback {U V : Set Four} (hU : IsOpen U) (hV : IsOpen V)
    {u : Four → Four} {g m : Metric4} {p : Four} (hp : p ∈ U) (hq : u p ∈ V)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g V) (hm : ContDiffOn ℝ 2 m V)
    (hgs : ∀ q ∈ V, (g q)ᵀ = g q) (hms : ∀ q ∈ V, (m q)ᵀ = m q)
    (hJ : IsUnit (jacobian u p).det) (hd : IsUnit (g (u p)).det) :
    ricciVariation (pullMetric u g) (pullMetric u m) p =
      (jacobian u p)ᵀ * ricciVariation g m (u p) * jacobian u p := by
  let J := jacobian u p
  have hGp := hg.contDiffAt (hV.mem_nhds hq)
  have hMp := hm.contDiffAt (hV.mem_nhds hq)
  have hUp := hu.contDiffAt (hU.mem_nhds hp)
  have hPG := pullMetric_smoothAt (n := 2) hUp hGp
  have hPM := pullMetric_smoothAt (n := 2) hUp hMp
  have hCont : Continuous fun t : ℝ => (affineMetric g m t (u p)).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hDen : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (affineMetric g m t (u p)).det := by
    have hz : (affineMetric g m 0 (u p)).det ≠ 0 := by simpa only [affineMetric_zero] using hd.ne_zero
    have hne := hCont.continuousAt.eventually_ne hz
    exact hne.mono fun _ ht => isUnit_iff_ne_zero.mpr ht
  have hEq : ∀ᶠ t in 𝓝 (0 : ℝ),
      ricci (affineMetric (pullMetric u g) (pullMetric u m) t) p =
        Jᵀ * ricci (affineMetric g m t) (u p) * J := by
    filter_upwards [hDen] with t ht
    rw [← flatFace_pullMetric_affine]
    refine ricci_pullback_on hU hV hp hq hu (hg.add (hm.const_smul t)) ?_ hJ ht
    intro q hq'
    simp only [affineMetric,Matrix.transpose_add,Matrix.transpose_smul,hgs q hq',hms q hq']
  ext i j
  have hDeriv₁ := hasDerivAt_ricci_affine (contDiffAt_metric_iff.mp hPG)
    (contDiffAt_metric_iff.mp hPM) (pullMetric_isUnit hJ hd) i j
  have hDeriv₂ : HasDerivAt (fun t => (Jᵀ * ricci (affineMetric g m t) (u p) * J) i j)
      ((Jᵀ * ricciVariation g m (u p) * J) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun b _ =>
      (HasDerivAt.fun_sum fun a _ => ((hasDerivAt_ricci_affine (contDiffAt_metric_iff.mp hGp)
        (contDiffAt_metric_iff.mp hMp) hd a b).const_mul (Jᵀ i a))).mul_const (J b j)
  exact hDeriv₁.unique (hDeriv₂.congr_of_eventuallyEq (hEq.mono fun _ ht =>
    congrArg (fun T : Tensor => T i j) ht))

end QG.Scalar.Laboratory
