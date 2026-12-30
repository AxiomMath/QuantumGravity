import QG.Canonical.RegularSlices

/-! The pointwise block algebra of the ADM metric. -/

noncomputable section
open scoped Classical Matrix
open QG.ScalarModel Matrix

namespace QG.Scalar.Geometry.ADM

theorem det_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ) (hs : h.IsSymm) :
    (assemble h N V).det = -(N ^ 2) * h.det := by
  let A := assemble h N V
  let c : Index → ℝ := Fin.cases 1 (-V)
  let row : Index → ℝ := ∑ k : Index, c k • A k
  have hrow : row = Fin.cases (-(N ^ 2)) 0 := by
    funext j
    rw [show row j = _ from Finset.sum_apply j _ _, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [A, c, assemble, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, one_mul, neg_mul, Finset.sum_neg_distrib]
      simp only [mul_comm (V _) (∑ _, _), add_assoc, add_neg_cancel, add_zero]
    · simp only [A, c, assemble, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, one_mul, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
      apply sub_eq_zero.mpr
      apply Finset.sum_congr rfl
      intro k _
      rw [hs.apply k i, mul_comm]
  have hdet : (A.updateRow 0 row).det = A.det := by
    simpa only [c, row, Fin.cases_zero, one_smul] using Matrix.det_updateRow_sum A 0 c
  rw [← hdet, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hrow, Matrix.updateRow_self, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  congr 1

theorem assemble_mulVec (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.IsSymm) (w : Index → ℝ) :
    let Y := h *ᵥ (fun i => w i.succ + V i * w 0)
    assemble h N V *ᵥ w = Fin.cases (-(N ^ 2) * w 0 + ∑ i, V i * Y i) Y := by
  dsimp only
  have hs (X : Axis → ℝ) :
      (∑ i, (h *ᵥ V) i * X i) = ∑ i, V i * (h *ᵥ X) i := by
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hh.apply j i]
    ring
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change (-(N ^ 2) + ∑ j, (h *ᵥ V) j * V j) * w 0 + ∑ j, (h *ᵥ V) j * w j.succ =
      -(N ^ 2) * w 0 + ∑ j, V j * (h *ᵥ (fun k => w k.succ + V k * w 0)) j
    rw [← hs]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]
    ring
  · rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change (h *ᵥ V) j * w 0 + ∑ k, h j k * w k.succ =
      ∑ k, h j k * (w k.succ + V k * w 0)
    simp only [mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    exact add_comm _ _


theorem assemble_symm (h : Mat3) (N : ℝ) (V : Axis → ℝ) (hs : h.IsSymm) :
    (assemble h N V).IsSymm := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases rfl (fun _ => rfl) j
  · exact Fin.cases rfl (fun b => hs.apply a b) j

theorem massElement_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.PosDef) (hn : 0 < N) :
    massElement (assemble h N V) = N * Real.sqrt h.det := by
  rw [massElement, det_assemble _ _ _ (isHermitian_iff_isSymm.mp hh.1), neg_mul, neg_neg,
    Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hn.le]

/-- Applying the inverse ADM metric to a covector, in the time and spatial slots. -/
theorem inv_assemble_mulVec (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.PosDef) (hn : 0 < N) (d : Form4) :
    let a : Axis → ℝ := fun j => d j.succ
    let b := (d 0 - ∑ j, V j * a j) / N
    (assemble h N V)⁻¹ *ᵥ d =
      Fin.cases (-b / N) (fun j => (h⁻¹ *ᵥ a) j + V j * b / N) := by
  dsimp only
  let a : Axis → ℝ := fun j => d j.succ
  let b := (d 0 - ∑ j, V j * a j) / N
  let w : Form4 := Fin.cases (-b / N) (fun j => (h⁻¹ *ᵥ a) j + V j * b / N)
  have hs := isHermitian_iff_isSymm.mp hh.1
  have hu : IsUnit (assemble h N V).det := by
    rw [det_assemble h N V hs]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn.ne')) hh.det_pos.ne')
  have hh' : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hX : (fun i : Axis => w i.succ + V i * w 0) = h⁻¹ *ᵥ a := by
    funext i
    change (h⁻¹ *ᵥ a) i + V i * b / N + V i * (-b / N) = _
    ring
  have hw : assemble h N V *ᵥ w = d := by
    rw [assemble_mulVec h N V hs w, hX, mulVec_mulVec, mul_nonsing_inv _ hh', one_mulVec]
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change -(N ^ 2) * (-b / N) + ∑ j, V j * a j = d 0
    dsimp only [b]
    field_simp [hn.ne']
    ring
  change _ = w
  calc
    (assemble h N V)⁻¹ *ᵥ d = (assemble h N V)⁻¹ *ᵥ (assemble h N V *ᵥ w) :=
      congrArg _ hw.symm
    _ = w := by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

end QG.Scalar.Geometry.ADM
