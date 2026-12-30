import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarSource

/-! The actual densitized scalar coefficients and their first spatial
derivatives on both sides of the selected radial tangent. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private det_smooth inverse_differentiableAt matD_inv_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem partialD_volume {H : Metric3} (hH : MatSmooth 1 H)
    {x : Space3} (hx : 0 < (H x).det) (k : Axis) :
    partialD (fun y => Real.sqrt (H y).det) k x =
      Real.sqrt (H x).det * (matD H k x * (H x)⁻¹).trace / 2 := by
  have hd := ((det_smooth hH).differentiable one_ne_zero x).hasFDerivAt.sqrt hx.ne'
  have he := partialD_det hH k x (isUnit_iff_ne_zero.mpr hx.ne')
  rw [partialD, hd.fderiv, _root_.smul_apply, smul_eq_mul, ← show partialD (fun y => (H y).det) k x =
    fderiv ℝ (fun y => (H y).det) x (axis k) from rfl, he]
  have hp := (Real.sqrt_pos.mpr hx).ne'
  have hv := Real.sq_sqrt hx.le
  field_simp [hp]
  linear_combination -(matD H k x * (H x)⁻¹).trace * hv

private theorem partialD_volume_inverse {H : Metric3} (hH : MatSmooth 1 H)
    {x : Space3} (hx : 0 < (H x).det) (k : Axis) :
    partialD (fun y => (Real.sqrt (H y).det)⁻¹) k x =
      -(Real.sqrt (H x).det)⁻¹ * (matD H k x * (H x)⁻¹).trace / 2 := by
  have hp := (Real.sqrt_pos.mpr hx).ne'
  have hs := ((det_smooth hH).differentiable one_ne_zero x).sqrt hx.ne'
  have h := (hasDerivAt_inv hp).comp_hasFDerivAt x hs.hasFDerivAt
  change fderiv ℝ ((fun z : ℝ => z⁻¹) ∘ fun y => Real.sqrt (H y).det) x (axis k) = _
  rw [h.fderiv, _root_.smul_apply, smul_eq_mul, ← show partialD (fun y => Real.sqrt (H y).det) k x =
    fderiv ℝ (fun y => Real.sqrt (H y).det) x (axis k) from rfl, partialD_volume hH hx]
  field_simp [hp]

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

abbrev scalarTimeCoeff (r : SelectedScalarDirection A K C) (s : ℝ) (x : Space3) : ℝ :=
  r.lapse s x * (Real.sqrt (r.metric s x).det)⁻¹

abbrev scalarFluxCoeff (r : SelectedScalarDirection A K C) (s : ℝ) (i j : Axis) (x : Space3) : ℝ :=
  r.lapse s x * Real.sqrt (r.metric s x).det * (r.metric s x)⁻¹ i j

theorem lapse_value_ray (hK : IsCompact K) (hC : 0 ≤ C) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) lapse :=
  (CoefficientRay.const weight_nonneg 1).add (aux_value_ray hK hC (true,none))

theorem lapse_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (k : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s => partialD (r.lapse s) k) := by
  refine (aux_gradient_ray hK hC (true,none) k).eventuallyEq fun r x =>
    Eventually.of_forall fun s => ?_
  change partialD (auxiliarySlot (r.aux s) (true,none)) k x =
    partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) k x
  simp only [partialD, fderiv_const_add]

theorem volume_ray (hK : IsCompact K) (hC : 0 ≤ C) :
    CoefficientRay (weight (A := A) (K := K) (C := C))
      (fun r s x => Real.sqrt (r.metric s x).det) := by
  refine ((coefficient_det weight_nonneg (metric_ray (A := A) hK hC)).mul weight_nonneg
    (volume_inverse_ray (A := A) hK hC)).eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  have hD : 0 < (r.metric s x).det := (hs.margins x).1.det_pos
  change (r.metric s x).det * (Real.sqrt (r.metric s x).det)⁻¹ = _
  calc
    _ = (Real.sqrt (r.metric s x).det) ^ 2 * (Real.sqrt (r.metric s x).det)⁻¹ :=
      congrArg (fun z : ℝ => z * (Real.sqrt (r.metric s x).det)⁻¹) (Real.sq_sqrt hD.le).symm
    _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hD).ne', mul_one]

private theorem trace_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (k : Axis) :
    RateRay (weight (A := A) (K := K) (C := C))
      (fun r s x => (matD (r.metric s) k x * (r.metric s x)⁻¹).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ fun i _ => RateRay.fun_sum Finset.univ fun j _ =>
    (metric_gradient_ray (A := A) hK hC k i j).mul_coefficient weight_nonneg (metric_inverse_ray (A := A) hK hC j i)

private theorem inverse_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (k i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C))
      (fun r s => partialD (fun x => (r.metric s x)⁻¹ i j) k) := by
  have h := rate_matrix_mul_coefficient weight_nonneg
    (coefficient_matrix_mul_rate weight_nonneg (metric_inverse_ray (A := A) hK hC) (metric_gradient_ray (A := A) hK hC k))
    (metric_inverse_ray (A := A) hK hC) i j
  refine (h.scale (-1)).eventuallyEq fun r x => ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hu hs
  have h := congrArg (fun M : Mat3 => M i j) (matD_inv_at (hu 1) (hs.margins x).1.det_pos.ne' k)
  simpa only [matD_apply, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] using h.symm

theorem time_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) scalarTimeCoeff :=
  (lapse_value_ray (A := A) hK hC).mul weight_nonneg (volume_inverse_ray (A := A) hK hC)

theorem flux_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r s => r.scalarFluxCoeff s i j) :=
  ((lapse_value_ray (A := A) hK hC).mul weight_nonneg (volume_ray (A := A) hK hC)).mul weight_nonneg
    (metric_inverse_ray (A := A) hK hC i j)

theorem time_coeff_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (k : Axis) :
    RateRay (weight (A := A) (K := K) (C := C))
      (fun r s => partialD (r.scalarTimeCoeff s) k) := by
  have h := (lapse_gradient_ray (A := A) hK hC k).mul_coefficient weight_nonneg (volume_inverse_ray (A := A) hK hC)
  have h' := (time_coeff_ray (A := A) hK hC).mul_rate weight_nonneg (trace_gradient_ray (A := A) hK hC k)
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
  dsimp only [scalarTimeCoeff]
  ring

theorem flux_coeff_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (k i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C))
      (fun r s => partialD (r.scalarFluxCoeff s i j) k) := by
  have hV := volume_ray (A := A) hK hC
  have hB := metric_inverse_ray (A := A) hK hC i j
  have h := ((lapse_gradient_ray (A := A) hK hC k).mul_coefficient weight_nonneg hV).mul_coefficient weight_nonneg hB
  have h' := (flux_coeff_ray (A := A) hK hC i j).mul_rate weight_nonneg (trace_gradient_ray (A := A) hK hC k)
  have h'' := ((lapse_value_ray (A := A) hK hC).mul weight_nonneg hV).mul_rate weight_nonneg
    (inverse_gradient_ray (A := A) hK hC k i j)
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
  dsimp only [scalarFluxCoeff, lapse, Pi.add_apply, Pi.one_apply]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
