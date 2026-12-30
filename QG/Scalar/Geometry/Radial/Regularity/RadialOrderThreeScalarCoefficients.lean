import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeCoefficients
import QG.Scalar.Geometry.Radial.Regularity.RadialHighSourceAlgebra

/-! Densitized scalar coefficients and their first spatial derivatives at order `m`. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar
  (CoefficientRay RateRay coefficient_matrix_mul_rate rate_matrix_mul_coefficient)

open private det_smooth inverse_differentiableAt matD_inv_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
open private partialD_volume partialD_volume_inverse from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorCoefficients

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}
private theorem trace_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (matD (r.metric s) k x * (r.metric s x)⁻¹).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ fun i _ => RateRay.fun_sum Finset.univ fun j _ =>
    (metric_gradient_ray (A := A) hK hC hm k i j).mul_coefficient (weight_nonneg m) (metric_inverse_ray (A := A) hK hC hm j i)

private theorem inverse_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (k i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (fun x => (r.metric s x)⁻¹ i j) k) := by
  have h := rate_matrix_mul_coefficient (weight_nonneg m)
    (coefficient_matrix_mul_rate (weight_nonneg m) (metric_inverse_ray (A := A) hK hC hm) (metric_gradient_ray (A := A) hK hC hm k))
    (metric_inverse_ray (A := A) hK hC hm) i j
  refine (h.scale (-1)).eventuallyEq fun r x => ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hu hs
  have h := congrArg (fun M : Mat3 => M i j) (matD_inv_at (hu 1) (hs.margins x).1.det_pos.ne' k)
  simpa only [matD_apply, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] using h.symm

theorem time_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) SelectedScalarDirection.scalarTimeCoeff :=
  (lapse_value_ray (A := A) hK hC hm).mul (weight_nonneg m) (volume_inverse_ray (A := A) hK hC hm)

theorem flux_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s => r.scalarFluxCoeff s i j) :=
  ((lapse_value_ray (A := A) hK hC hm).mul (weight_nonneg m) (volume_ray (A := A) hK hC hm)).mul (weight_nonneg m)
    (metric_inverse_ray (A := A) hK hC hm i j)

theorem time_coeff_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (r.scalarTimeCoeff s) k) := by
  have h := (lapse_gradient_ray (A := A) hK hC hm k).mul_coefficient (weight_nonneg m) (volume_inverse_ray (A := A) hK hC hm)
  have h' := (time_coeff_ray (A := A) hK hC hm).mul_rate (weight_nonneg m) (trace_gradient_ray (A := A) hK hC hm k)
  refine (h.sub (h'.scale (1/2))).eventuallyEq fun r x => ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hu hs
  have hD : 0 < (r.metric s x).det := (hs.margins x).1.det_pos
  have hN : DifferentiableAt ℝ (r.lapse s) x := (((hs.regular _ (auxiliarySlot_mem _ (true,none))).1 1).differentiable
    one_ne_zero x).const_add (1 : ℝ)
  have hv : DifferentiableAt ℝ (fun y => (Real.sqrt (r.metric s y).det)⁻¹) x :=
    (((det_smooth (hu 1)).differentiable one_ne_zero x).sqrt hD.ne').inv
    (Real.sqrt_pos.mpr hD).ne'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change _ = partialD (fun y => r.lapse s y * (Real.sqrt (r.metric s y).det)⁻¹) k x
  rw [partialD_mul hN hv, partialD_volume_inverse (hu 1) hD]
  dsimp only [SelectedScalarDirection.scalarTimeCoeff]
  ring

theorem flux_coeff_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (k i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (r.scalarFluxCoeff s i j) k) := by
  have hV := volume_ray (A := A) hK hC hm
  have hB := metric_inverse_ray (A := A) hK hC hm i j
  have h := ((lapse_gradient_ray (A := A) hK hC hm k).mul_coefficient (weight_nonneg m) hV).mul_coefficient (weight_nonneg m) hB
  have h' := (flux_coeff_ray (A := A) hK hC hm i j).mul_rate (weight_nonneg m) (trace_gradient_ray (A := A) hK hC hm k)
  have h'' := ((lapse_value_ray (A := A) hK hC hm).mul (weight_nonneg m) hV).mul_rate (weight_nonneg m)
    (inverse_gradient_ray (A := A) hK hC hm k i j)
  refine ((h.add (h'.scale (1/2))).add h'').eventuallyEq fun r x => ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hu hs
  have hD : 0 < (r.metric s x).det := (hs.margins x).1.det_pos
  have hN : DifferentiableAt ℝ (r.lapse s) x := (((hs.regular _ (auxiliarySlot_mem _ (true,none))).1 1).differentiable
    one_ne_zero x).const_add (1 : ℝ)
  have hv : DifferentiableAt ℝ (fun y => Real.sqrt (r.metric s y).det) x :=
    ((det_smooth (hu 1)).differentiable one_ne_zero x).sqrt hD.ne'
  have hInv := inverse_differentiableAt (hu 1) hD.ne' i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = partialD (fun y => r.lapse s y * Real.sqrt (r.metric s y).det * (r.metric s y)⁻¹ i j) k x
  have hNV : DifferentiableAt ℝ (fun y => r.lapse s y * Real.sqrt (r.metric s y).det) x := hN.mul hv
  rw [partialD_mul hNV hInv, partialD_mul hN hv, partialD_volume (hu 1) hD]
  dsimp only [SelectedScalarDirection.scalarFluxCoeff, SelectedScalarDirection.lapse, Pi.add_apply, Pi.one_apply]
  ring

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
