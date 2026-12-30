import QG.Scalar.Integration.Charts.ProperGaugeScalarCurrent
import QG.Scalar.Integration.Charts.ScalarCurrentADM

/-! ADM multipliers and scalar momentum under a chart that preserves the
spatial coordinates and has positive time speed on the slice. -/

noncomputable section

open Matrix QG.ScalarModel
open scoped Classical

namespace QG.Scalar.Integration

open QG.Scalar.Geometry.ADM (scalarCurrent)

/-- A positively oriented slice transition has determinant equal to its
time component when its spatial columns are the coordinate columns. -/
theorem gaugeOffsetJacobian_det {A : Tensor}
    (hColumns : ∀ (i : Index) (j : Axis), A i j.succ = (Pi.single j.succ 1 : Form4) i) :
    A.det = A 0 0 := by
  have hSpatial : A.submatrix Fin.succ Fin.succ = (1 : Mat3) := by
    ext i j
    simp [hColumns, Pi.single_apply, Matrix.one_apply]
  have hTimeRow (j : Axis) : A 0 j.succ = 0 := by simp [hColumns, Fin.succ_ne_zero]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hSpatial, Matrix.det_one,
    mul_one, hTimeRow, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- The induced metric is preserved, while lapse and shift record the
time column of the same-slice Jacobian. -/
theorem gaugeOffset_pullMetric_adm {A g : Tensor}
    (hColumns : ∀ (i : Index) (j : Axis), A i j.succ = (Pi.single j.succ 1 : Form4) i)
    (hTime : 0 < A 0 0) (hPos : (spatialBlock g).PosDef) :
    let k := Aᵀ * g * A
    spatialBlock k = spatialBlock g ∧
    lapseOf k = A 0 0 * lapseOf g ∧
    ∀ i : Axis, shiftOf k i = A i.succ 0 + A 0 0 * shiftOf g i := by
  let k := Aᵀ * g * A
  let h := spatialBlock g
  let b : Axis → ℝ := fun i => A i.succ 0
  have hSpatial : spatialBlock k = h := by
    ext i j
    simp only [k, h, spatialBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hColumns, Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hInvTime (u : Tensor) : u⁻¹ 0 0 = (spatialBlock u).det / u.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]
  have hLapse : lapseOf k = A 0 0 * lapseOf g := by
    rw [lapseOf, lapseOf, hInvTime, hInvTime, hSpatial,
      show k.det = A 0 0 * g.det * A 0 0 by
        simp only [k, Matrix.det_mul, Matrix.det_transpose, gaugeOffsetJacobian_det hColumns]]
    have he : -((h.det / (A 0 0 * g.det * A 0 0))⁻¹) =
        (A 0 0)^2 * -(((spatialBlock g).det / g.det)⁻¹) := by
      simp only [h, div_eq_mul_inv, _root_.mul_inv_rev, inv_inv, pow_two]
      ring
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hTime.le]
  have hSym : h.IsSymm := isHermitian_iff_isSymm.mp hPos.1
  have hLower : (fun j : Axis => k 0 j.succ) =
      A 0 0 • (fun j : Axis => g 0 j.succ) + h *ᵥ b := by
    funext j
    change (Aᵀ * g * A) 0 j.succ =
      A 0 0 * g 0 j.succ + (∑ i : Axis, h j i * b i)
    calc
      _ = (Aᵀ * g) 0 j.succ := by
        simp only [Matrix.mul_apply, hColumns, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = _ := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          change b i * h i j = h j i * b i
          rw [hSym.apply j i, mul_comm]
  refine ⟨hSpatial, hLapse, fun i => ?_⟩
  have hShift : shiftOf k = h⁻¹ *ᵥ (fun j => k 0 j.succ) := by
    unfold shiftOf
    rw [hSpatial]
    rfl
  rw [hShift, hLower, mulVec_add, mulVec_smul, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPos.det_pos.ne'), one_mulVec]
  exact add_comm _ _

/-- The scalar current has unchanged time flux across a same-slice transition,
so its canonical scalar momentum is preserved. -/
theorem gaugeOffset_pullback_scalarPi {Z W : Development} {p q : Four} {A : Tensor}
    (hColumns : ∀ (i : Index) (j : Axis), A i j.succ = (Pi.single j.succ 1 : Form4) i)
    (hTime : 0 < A 0 0) (hSym : (Z.1 p).IsSymm)
    (hPos : (spatialBlock (Z.1 p)).PosDef) (hDet : (Z.1 p).det < 0)
    (hMetric : W.1 q = Aᵀ * Z.1 p * A)
    (hScalar : (fun i => d4 W.2 i q) = Aᵀ *ᵥ (fun i => d4 Z.2 i p)) :
    scalarPi W q = scalarPi Z p := by
  have hA : 0 < A.det := gaugeOffsetJacobian_det hColumns ▸ hTime
  have hSym' : (W.1 q).IsSymm := by
    rw [hMetric]
    change (Aᵀ * Z.1 p * A)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSym.eq, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hPos' : (spatialBlock (W.1 q)).PosDef := by
    rw [hMetric, (gaugeOffset_pullMetric_adm hColumns hTime hPos).1]
    exact hPos
  have hDet' : (W.1 q).det < 0 := by
    rw [hMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA hDet) hA
  let C : Form4 := fun i => scalarCurrent Z.1 Z.2 i p
  have hC : ∀ (i : Index) (j : Axis),
      (A.updateCol 0 C) i j.succ = (Pi.single j.succ 1 : Form4) i := by
    intro i j
    rw [Matrix.updateCol_ne j.succ_ne_zero, hColumns]
  have hCur := ProperGauge.scalarCurrent_time_eq_det hA hDet hMetric hScalar
  rw [gaugeOffsetJacobian_det hC, Matrix.updateCol_self] at hCur
  have hOld := (scalarCurrent_split_at Z p hSym hPos hDet).1
  have hNew := (scalarCurrent_split_at W q hSym' hPos' hDet').1
  change scalarCurrent W.1 W.2 0 q = scalarCurrent Z.1 Z.2 0 p at hCur
  rwa [hNew, hOld, neg_inj] at hCur

end QG.Scalar.Integration
