import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFreeInputs
import QG.Scalar.Geometry.Radial.Evolution.RadialScalarDensityPrice

/-! Metric determinant and inverse-density rays of the selected branch. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem metric_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C) (x : Space3) :
    r.metric 0 x = r.frozenConformal x • (1 : Mat3) := by
  ext i j
  simp only [metric, r.free_zero, (r.stationary hK).1, Fields.metric, Energy.data,
    Energy.potentials, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [(scalarOnly_tensor_fields (A.lift r.t).1 i j).1, Pi.zero_apply, mul_zero, add_zero]
  rfl

theorem det_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C) (x : Space3) :
    (r.metric 0 x).det = r.frozenConformal x ^ 3 := by
  rw [r.metric_zero hK x, Matrix.det_smul]
  simp

theorem inverse_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C) (x : Space3) :
    (r.metric 0 x)⁻¹ = (r.frozenConformal x)⁻¹ • (1 : Mat3) := by
  have h : IsUnit ((1 : Mat3).det) := by simp
  let : Invertible (r.frozenConformal x) :=
    invertibleOfNonzero (zero_lt_one.trans_le (r.frozenConformal_ge_one x)).ne'
  rw [r.metric_zero hK x, Matrix.inv_smul _ _ h, invOf_eq_inv, inv_one]

theorem frozenConformal_price (hK : IsCompact K) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r _ => r.frozenConformal) := by
  obtain ⟨B,hB,h⟩ := centre_word_price (A := A) hK
  have hU : CoefficientRay (weight (A := A) (K := K) (C := C))
      (fun r _ => auxiliarySlot (A.a r.t) (false,none)) :=
    CoefficientRay.frozen weight_nonneg ⟨B,hB,fun r =>
      ⟨(h r.t r.ht (false,none) [] (by simp)).1,(h r.t r.ht (false,none) [] (by simp)).2.1⟩⟩
  exact (CoefficientRay.const weight_nonneg 1).add hU

theorem frozen_negative_power (hK : IsCompact K) (p : ℝ) (hp : p ≤ 0) :
    ∃ B ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C),
      RadialCoefficientJets B (fun x => r.frozenConformal x ^ p) ∧
      RadialValueJets B (fun x => r.frozenConformal x ^ p) := by
  obtain ⟨B,hB,h⟩ := centre_word_price (A := A) hK
  have hs (r : SelectedScalarDirection A K C) (n : ℕ) : ContDiff ℝ n r.frozenConformal :=
    contDiff_const.add (((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ (false,none))).1 n)
  have hd (r : SelectedScalarDirection A K C) (i : Axis) : partialD r.frozenConformal i =
      partialD (auxiliarySlot (A.a r.t) (false,none)) i := by
    funext x
    change partialD (fun x => 1 + (A.a r.t).1.1 x) i x =
      partialD (auxiliarySlot (A.a r.t) (false,none)) i x
    simp only [partialD, fderiv_const_add]
    rfl
  exact radial_negative_power_jet_price hB hs frozenConformal_ge_one
    (fun r i => by rw [hd]; exact (h r.t r.ht _ [i] (by simp)).1)
    (fun r i => by rw [hd]; exact (h r.t r.ht _ [i] (by simp)).2.2 (by simp)) p hp

theorem frozen_inverse_price (hK : IsCompact K) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r _ x => (r.frozenConformal x)⁻¹) := by
  refine CoefficientRay.frozen weight_nonneg ?_
  simpa only [Real.rpow_neg_one] using (frozen_negative_power (A := A) (C := C) hK (-1) (by norm_num))

theorem det_rpow_ray (hK : IsCompact K) (hC : 0 ≤ C) (p : ℝ) (hp : p ≤ 0) :
    CoefficientRay (weight (A := A) (K := K) (C := C))
      (fun r s x => (r.metric s x).det ^ p) := by
  have hDet := coefficient_det weight_nonneg (metric_ray (A := A) hK hC)
  have he (q : ℝ) (hq : q ≤ 0) : ∃ B ≥ 0, ∀ (r : SelectedScalarDirection A K C),
      RadialCoefficientJets B (fun x => (r.metric 0 x).det ^ q) ∧
      RadialValueJets B (fun x => (r.metric 0 x).det ^ q) := by
    have hpow (r : SelectedScalarDirection A K C) (x : Space3) :
        (r.metric 0 x).det ^ q = r.frozenConformal x ^ (3*q) := by
      rw [r.det_zero hK, Real.rpow_mul (zero_le_one.trans (r.frozenConformal_ge_one x)),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    simpa only [hpow] using frozen_negative_power (A := A) (C := C) hK (3*q) (by linarith)
  exact hDet.rpow_of_base weight_nonneg p (fun r x => by
    rw [r.det_zero hK]; exact pow_pos (zero_lt_one.trans_le (r.frozenConformal_ge_one x)) _)
    (he p hp) (he (p-1) (by linarith))

theorem det_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) :
    CoefficientRay (weight (A := A) (K := K) (C := C))
      (fun r s x => (r.metric s x).det⁻¹) := by
  simpa only [Real.rpow_neg_one] using det_rpow_ray (A := A) hK hC (-1) (by norm_num)

theorem volume_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) :
    CoefficientRay (weight (A := A) (K := K) (C := C))
      (fun r s x => (Real.sqrt (r.metric s x).det)⁻¹) := by
  refine (det_rpow_ray hK hC (-(1/2)) (by norm_num)).eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  have hd : 0 ≤ (r.metric s x).det := (hs.margins x).1.det_pos.le
  rw [Real.rpow_neg hd, Real.sqrt_eq_rpow]

theorem metric_inverse_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    CoefficientRay (weight (A := A) (K := K) (C := C))
      (fun r s x => (r.metric s x)⁻¹ i j) := by
  let M : MatrixRay (SelectedScalarDirection A K C) := fun r s x =>
    (r.metric s x).updateRow j (Pi.single i 1)
  have hM (a b : Axis) : CoefficientRay weight (fun r s x => M r s x a b) := by
    by_cases ha : a = j
    · subst a
      simp only [M, Matrix.updateRow_self]
      exact CoefficientRay.const weight_nonneg _
    · simpa only [M, Matrix.updateRow_ne ha] using metric_ray (A := A) hK hC a b
  have h := (det_inverse_ray (A := A) hK hC).mul weight_nonneg (coefficient_det weight_nonneg hM)
  refine h.eventuallyEq fun r x => Filter.Eventually.of_forall fun s => ?_
  change (r.metric s x).det⁻¹ * (M r s x).det = (r.metric s x)⁻¹ i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
