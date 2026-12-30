import QG.ScalarModel.Spacetime
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Recovery of the ADM variables from the assembled metric. -/

noncomputable section

namespace QG.Canonical.Energy

open QG.ScalarModel Matrix

theorem spatialBlock_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ) :
    spatialBlock (assemble h N V) = h := by
  ext i j
  rfl

theorem shiftOf_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ) (hh : h.PosDef) :
    shiftOf (assemble h N V) = V := by
  funext i
  rw [shiftOf, spatialBlock_assemble]
  change (h⁻¹ *ᵥ (h *ᵥ V)) i = V i
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det h).mp hh.isUnit), one_mulVec]

private theorem assemble_mulVec (h : Mat3) (N : ℝ) (V : Axis → ℝ)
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

private theorem assemble_det_ne_zero (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.PosDef) (hN : 0 < N) : (assemble h N V).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw, hw0⟩ := (exists_mulVec_eq_zero_iff (M := assemble h N V)).2 hdet
  let X : Axis → ℝ := fun i => w i.succ + V i * w 0
  have he : Fin.cases (motive := fun _ : Index => ℝ)
      (-(N ^ 2) * w 0 + ∑ i, V i * (h *ᵥ X) i) (h *ᵥ X) = 0 :=
    (assemble_mulVec h N V (isHermitian_iff_isSymm.mp hh.1) w).symm.trans hw0
  have hs : h *ᵥ X = 0 := by
    funext i
    exact congrFun he i.succ
  have hX : X = 0 := hh.mulVec_injective (hs.trans (mulVec_zero _).symm)
  have ht : -(N ^ 2) * w 0 = 0 := by
    have ht' := congrFun he (0 : Index)
    simpa only [Fin.cases_zero, hs, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using ht'
  have hwTime := (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hN.ne'))
  apply hw
  funext i
  refine Fin.cases hwTime (fun j => ?_) i
  simpa only [X, hwTime, mul_zero, add_zero, Pi.zero_apply] using congrFun hX j

theorem lapseOf_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.PosDef) (hN : 0 < N) : lapseOf (assemble h N V) = N := by
  let w : Index → ℝ := Fin.cases (-(N ^ 2)⁻¹) (fun i => V i * (N ^ 2)⁻¹)
  have hX : (fun i : Axis => w i.succ + V i * w 0) = 0 := by
    funext i
    change V i * (N ^ 2)⁻¹ + V i * (-(N ^ 2)⁻¹) = 0
    rw [mul_neg, add_neg_cancel]
  have hTime : -(N ^ 2) * w 0 = 1 := by
    change -(N ^ 2) * -(N ^ 2)⁻¹ = 1
    rw [neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero _ hN.ne')]
  have hw : assemble h N V *ᵥ w = Pi.single 0 1 := by
    rw [assemble_mulVec h N V (isHermitian_iff_isSymm.mp hh.1) w]
    rw [hX, mulVec_zero]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
        Fin.cases_zero, Pi.single_eq_same] using hTime
    · simp [Fin.succ_ne_zero]
  have hInv : (assemble h N V)⁻¹ *ᵥ Pi.single 0 1 = w := by
    rw [← hw, mulVec_mulVec, nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (assemble_det_ne_zero h N V hh hN)), one_mulVec]
  have hEntry : (assemble h N V)⁻¹ 0 0 = -(N ^ 2)⁻¹ := by
    simpa only [mulVec_single_one, col_apply, w, Fin.cases_zero] using congrFun hInv (0 : Index)
  rw [lapseOf, hEntry, inv_neg, inv_inv, neg_neg, Real.sqrt_sq hN.le]

end QG.Canonical.Energy
