import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeInputs

/-! Metric, volume, and lapse coefficients at the same order as the energy norm. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientRay RateRay CoefficientJets RateJets ValueJets coefficient_det negative_power_jet_price)
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private det_smooth inverse_differentiableAt matD_inv_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
open private partialD_volume partialD_volume_inverse from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorCoefficients

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι : Type*} {m : ℕ} {N : ι → ℝ}
variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}
theorem det_rpow_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (p : ℝ) (hp : p ≤ 0) :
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

theorem det_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (r.metric s x).det⁻¹) := by
  simpa only [Real.rpow_neg_one] using det_rpow_ray (A := A) hK hC hm (-1) (by norm_num)

theorem volume_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => (Real.sqrt (r.metric s x).det)⁻¹) := by
  refine (det_rpow_ray hK hC hm (-(1/2)) (by norm_num)).eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  have hd : 0 ≤ (r.metric s x).det := (hs.margins x).1.det_pos.le
  rw [Real.rpow_neg hd, Real.sqrt_eq_rpow]

theorem metric_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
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

theorem lapse_value_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) SelectedScalarDirection.lapse :=
  (CoefficientRay.const (weight_nonneg m) 1).add (aux_value_ray hK hC hm (true,none))

theorem lapse_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s => partialD (r.lapse s) k) := by
  refine (aux_gradient_ray hK hC hm (true,none) k).eventuallyEq fun r x =>
    Eventually.of_forall fun s => ?_
  change partialD (auxiliarySlot (r.aux s) (true,none)) k x =
    partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) k x
  simp only [partialD, fderiv_const_add]

theorem volume_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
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

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
