import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarInputs

/-! Densitized scalar coefficients and their first spatial derivatives. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private det_smooth inverse_differentiableAt matD_inv_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
open private partialD_volume partialD_volume_inverse from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorCoefficients

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι : Type*} {m : ℕ} {N : ι → ℝ}
private theorem coefficient_matrix_mul_rate {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (B a s x * P a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ (fun k _ => (hB i k).mul_rate hN (hP k j))

private theorem rate_matrix_mul_coefficient {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j))
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (P a s x * B a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ (fun k _ => (hP i k).mul_coefficient hN (hB k j))


variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}
theorem det_rpow_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (p : ℝ) (hp : p ≤ 0) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (r.metric s x).det ^ p) := by
  have hDet := coefficient_det (weight_nonneg m) (metric_ray (A := A) hK hC hm)
  have he (q : ℝ) (hq : q ≤ 0) : ∃ B ≥ 0, ∀ (r : SelectedScalarDirection A K C),
      CoefficientJets m B (fun x => (r.metric 0 x).det ^ q) ∧
      ValueJets m B (fun x => (r.metric 0 x).det ^ q) := by
    have hpow (r : SelectedScalarDirection A K C) (x : Space3) :
        (r.metric 0 x).det ^ q = r.frozenConformal x ^ (3*q) := by
      rw [r.det_zero hK, Real.rpow_mul (zero_le_one.trans (r.frozenConformal_ge_one x)),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    simpa only [hpow] using frozen_negative_power (A := A) (C := C) hK m (3*q) (by linarith)
  exact hDet.rpow_of_base (weight_nonneg m) p (fun r x => by
    rw [r.det_zero hK]; exact pow_pos (zero_lt_one.trans_le (r.frozenConformal_ge_one x)) _)
    (he p hp) (he (p-1) (by linarith))

theorem det_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (r.metric s x).det⁻¹) := by
  simpa only [Real.rpow_neg_one] using det_rpow_ray (A := A) hK hC hm (-1) (by norm_num)

theorem volume_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (Real.sqrt (r.metric s x).det)⁻¹) := by
  refine (det_rpow_ray hK hC hm (-(1/2)) (by norm_num)).eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  have hd : 0 ≤ (r.metric s x).det := (hs.margins x).1.det_pos.le
  rw [Real.rpow_neg hd, Real.sqrt_eq_rpow]

theorem metric_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (r.metric s x)⁻¹ i j) := by
  let M : MatrixRay (SelectedScalarDirection A K C) := fun r s x =>
    (r.metric s x).updateRow j (Pi.single i 1)
  have hM (a b : Axis) : CoefficientRay m (weight m) (fun r s x => M r s x a b) := by
    by_cases ha : a = j
    · subst a
      simp only [M, Matrix.updateRow_self]
      exact CoefficientRay.const (weight_nonneg m) _
    · simpa only [M, Matrix.updateRow_ne ha] using metric_ray (A := A) hK hC hm a b
  have h := (det_inverse_ray (A := A) hK hC hm).mul (weight_nonneg m) (coefficient_det (weight_nonneg m) hM)
  refine h.eventuallyEq fun r x => Filter.Eventually.of_forall fun s => ?_
  change (r.metric s x).det⁻¹ * (M r s x).det = (r.metric s x)⁻¹ i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]

theorem lapse_value_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) SelectedScalarDirection.lapse :=
  (CoefficientRay.const (weight_nonneg m) 1).add (aux_value_ray hK hC hm (true,none))

theorem lapse_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s => partialD (r.lapse s) k) := by
  refine (aux_gradient_ray hK hC hm (true,none) k).eventuallyEq fun r x =>
    Eventually.of_forall fun s => ?_
  change partialD (auxiliarySlot (r.aux s) (true,none)) k x =
    partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) k x
  simp only [partialD, fderiv_const_add]

theorem volume_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => Real.sqrt (r.metric s x).det) := by
  refine ((coefficient_det (weight_nonneg m) (metric_ray (A := A) hK hC hm)).mul (weight_nonneg m)
    (volume_inverse_ray (A := A) hK hC hm)).eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  have hD : 0 < (r.metric s x).det := (hs.margins x).1.det_pos
  change (r.metric s x).det * (Real.sqrt (r.metric s x).det)⁻¹ = _
  calc
    _ = (Real.sqrt (r.metric s x).det) ^ 2 * (Real.sqrt (r.metric s x).det)⁻¹ :=
      congrArg (fun z : ℝ => z * (Real.sqrt (r.metric s x).det)⁻¹) (Real.sq_sqrt hD.le).symm
    _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hD).ne', mul_one]

private theorem trace_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (matD (r.metric s) k x * (r.metric s x)⁻¹).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ fun i _ => RateRay.fun_sum Finset.univ fun j _ =>
    (metric_gradient_ray (A := A) hK hC hm k i j).mul_coefficient (weight_nonneg m) (metric_inverse_ray (A := A) hK hC hm j i)

private theorem inverse_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (k i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (fun x => (r.metric s x)⁻¹ i j) k) := by
  have h := rate_matrix_mul_coefficient (weight_nonneg m)
    (coefficient_matrix_mul_rate (weight_nonneg m) (metric_inverse_ray (A := A) hK hC hm) (metric_gradient_ray (A := A) hK hC hm k))
    (metric_inverse_ray (A := A) hK hC hm) i j
  refine (h.scale (-1)).eventuallyEq fun r x => ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hu hs
  have h := congrArg (fun M : Mat3 => M i j) (matD_inv_at (hu 1) (hs.margins x).1.det_pos.ne' k)
  simpa only [matD_apply, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] using h.symm

theorem time_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) SelectedScalarDirection.scalarTimeCoeff :=
  (lapse_value_ray (A := A) hK hC hm).mul (weight_nonneg m) (volume_inverse_ray (A := A) hK hC hm)

theorem flux_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s => r.scalarFluxCoeff s i j) :=
  ((lapse_value_ray (A := A) hK hC hm).mul (weight_nonneg m) (volume_ray (A := A) hK hC hm)).mul (weight_nonneg m)
    (metric_inverse_ray (A := A) hK hC hm i j)

theorem time_coeff_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (k : Axis) :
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

theorem flux_coeff_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (k i j : Axis) :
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

end QG.Scalar.Geometry.Dirichlet.HighScalar
