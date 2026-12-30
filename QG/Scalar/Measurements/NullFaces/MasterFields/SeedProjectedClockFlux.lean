import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockRead
/-! Derivative of the shift read in the curved angular trace. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge tangentBlock tangentMix rawEven φr)
open QG.Scalar.Barriers (dot3_scale)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private flatRicci_cutDerivative_angularProduct from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private facePolar_sphereHessContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The clock flux is the derivative of the weighted shift read. The
monopole has zero flux because its harmonic gradient vanishes. -/
theorem seedSphere_clockFlux_read_at (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {u r : ℝ} (hr : r ≠ 0)
    (hm : ∀ n : Angle, ∀ i, ContDiffAt ℝ 1 (seedSphereShift D v i) ((u,r),n.val)) :
    let U (s : ℝ) :=
      (∫ n : Angle, seedSphereShiftRead D H j v ((u,s),n.val) ∂solid) / (s^2 * angular j)
    (∫ n : Angle, ∑ i : Axis, seedSphereClockFluxAt D v (u,r) i n.val *
      sphereGradient (H.atMode j) n.val i ∂solid) =
      angular j * deriv (fun s => s^4 * U s) r / r^2 := by
  intro U
  by_cases hj : j.degree = 0
  · have ha : angular j = 0 := by simp [angular,hj]
    simp only [ha, seedSphere_zero_gradient H j hj, WithLp.ofLp_zero, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, integral_zero, zero_mul, zero_div]
  have ha : angular j ≠ 0 := by
    have h : (0 : ℝ) < j.degree := by exact_mod_cast Nat.pos_of_ne_zero hj
    exact (mul_pos h (by positivity : 0 < (j.degree : ℝ)+1)).ne'
  let M (s : ℝ) := ∫ n : Angle, seedSphereShiftRead D H j v ((u,s),n.val) ∂solid
  let M₁ (n : Angle) := flatRicciCutDerivative (seedSphereShiftRead D H j v) ((u,r),n.val)
  have hReg (n : Angle) := seedSphere_shiftRead_contDiffAt D H j v (p := ((u,r),n.val)) (k := 1)
    (mem_sphere_zero_iff_norm.mp n.property) (by decide) (hm n)
  have hM : HasDerivAt M (∫ n : Angle, M₁ n ∂solid) r :=
    flatRicciCut_integral_hasDerivAt hReg
  have hI : Integrable (fun n : Angle => seedSphereShiftRead D H j v ((u,r),n.val)) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (hReg n).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have hI₁ : Integrable M₁ solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((((hReg n).fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hD : HasDerivAt (fun s => s^4 * U s)
      ((2*r*M r+r^2*∫ n : Angle, M₁ n ∂solid)/angular j) r := by
    refine (((((hasDerivAt_id' r).pow 2).mul hM).div_const (angular j)).congr_deriv (by simp only [Pi.pow_apply]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hr] with s hs
    change s^4 * (M s/(s^2*angular j)) = s^2 * M s / angular j
    field_simp [hs,ha]
  have hPoint (n : Angle) : (∑ i : Axis, seedSphereClockFluxAt D v (u,r) i n.val *
      sphereGradient (H.atMode j) n.val i) = M₁ n + (2/r)*seedSphereShiftRead D H j v ((u,r),n.val) := by
    rw [show M₁ n = _ from seedSphere_shiftRead_cut D H j v (p := ((u,r),n.val)) (mem_sphere_zero_iff_norm.mp n.property)
      (fun i => (hm n i).differentiableAt_one)]
    simp only [seedSphereShiftRead, Finset.mul_sum, ← Finset.sum_add_distrib, seedSphereClockFluxAt]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (.of_forall hPoint), integral_add hI₁ (hI.const_mul _), integral_const_mul,hD.deriv]
  change _ + (2/r)*M r = _
  field_simp [hr,ha]
  ring

theorem seedSphere_clockFlux_read (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {r : ℝ} (hr : r ≠ 0)
    (hm : ∀ n : Angle, ∀ i, ContDiffAt ℝ 1 (seedSphereShift D v i) ((0,r),n.val)) :
    (∫ n : Angle, ∑ i : Axis, seedSphereClockFlux D v r i n.val *
      sphereGradient (H.atMode j) n.val i ∂solid) =
      angular j * deriv (fun s => s^4 * seedProjectedShift D H j v s) r / r^2 := by
  simpa only [seedProjectedShift_eq, seedSphereClockFlux] using
    seedSphere_clockFlux_read_at D H j v (u := 0) hr hm

end QG.Scalar.Laboratory
