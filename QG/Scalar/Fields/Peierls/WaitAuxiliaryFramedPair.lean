import QG.Scalar.Fields.Peierls.WaitAuxiliaryEinsteinTrace
import QG.Scalar.Fields.Reconstruction.StressVariation

/-! The ADM test pairing in a lapse-scaled normal frame. -/

noncomputable section

open QG.ScalarModel QG.Geometry Matrix
open scoped Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open private diagBlocks diagBlocks_inv contract_trace from QG.Scalar.Geometry.Spacetime.ADMGauss
open private contract_cycles from QG.Scalar.Fields.Reconstruction.StressVariation

private theorem contract_raise_frame (Q G T M : Tensor) (hQ : IsUnit Q.det)
    (hG : G.IsSymm) (hT : T.IsSymm) :
    contract (raise G T) M =
      contract (raise (Qᵀ * G * Q) (Qᵀ * T * Q)) (Qᵀ * M * Q) := by
  have hG' : (Qᵀ * G * Q).IsSymm := by
    change (Qᵀ * G * Q)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG.eq, Matrix.mul_assoc]
  have hT' : (Qᵀ * T * Q).IsSymm := by
    change (Qᵀ * T * Q)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hT.eq, Matrix.mul_assoc]
  rw [raise, raise, contract_cycles _ _ _ hG.inv hT, contract_cycles _ _ _ hG'.inv hT']
  have hEquiv : (Qᵀ * G * Q)⁻¹ * (Qᵀ * M * Q) * (Qᵀ * G * Q)⁻¹ =
      Q⁻¹ * (G⁻¹ * M * G⁻¹) * (Qᵀ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      _ = Q⁻¹ * G⁻¹ * ((Qᵀ)⁻¹ * Qᵀ) * M * (Q * Q⁻¹) * G⁻¹ * (Qᵀ)⁻¹ := by
        noncomm_ring
      _ = _ := by
        rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose Q hQ),
          Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one, Matrix.mul_one]
        noncomm_ring
  rw [hEquiv, contract_trace, contract_trace, hT.eq, hT'.eq]
  symm
  calc
    _ = (Qᵀ * (T * (Q * Q⁻¹) * (G⁻¹ * M * G⁻¹)) * (Qᵀ)⁻¹).trace := by noncomm_ring
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose Q hQ), Matrix.one_mul]

/-- Contract the geometric residual against an ADM metric probe whose
normal-frame components are the assembled metric derivative. The result
is the canonical spatial momentum and multiplier residual pairing. -/
theorem adm_auxiliary_residual_pair (h : Mat3) (N γ : ℝ) (V : Axis → ℝ)
    (hh : h.PosDef) (hn : 0 < N) (hγ : γ ≠ 0)
    (T M : Tensor) (hT : T.IsSymm) (dH : Mat3) (dN : ℝ) (dV : Axis → ℝ)
    (D : Mat3) (C : ℝ) (Cᵢ : Axis → ℝ)
    (hResidual : let Q := shiftFrame V
      let v := Real.sqrt h.det
      let R := Qᵀ * T * Q
      R 0 0 = -N^2 * γ / (2 * v) * C ∧
      (∀ j : Axis, R 0 j.succ = -N * γ / (2 * v) * Cᵢ j) ∧
      ∀ i j : Axis, R i.succ j.succ = ((γ / (N * v)) • (h * D * h)) i j)
    (hProbe : let Q := shiftFrame V
      Qᵀ * M * Q = Matrix.of (Fin.cases (Fin.cases (-2 * N * dN) (h *ᵥ dV))
        fun i => Fin.cases ((h *ᵥ dV) i) (dH i))) :
    contract (raise (assemble h N V) ((-γ⁻¹) • T)) M * massElement (assemble h N V) =
      -(dot3 D dH + dN * C + ∑ i : Axis, dV i * Cᵢ i) := by
  let G := assemble h N V
  let Q := shiftFrame V
  let v := Real.sqrt h.det
  let B := h⁻¹
  let R := Qᵀ * T * Q
  let W := Qᵀ * M * Q
  let Z := raise (Qᵀ * G * Q) W
  have hs : h.IsSymm := isHermitian_iff_isSymm.mp hh.1
  have hG : G.IsSymm := by
    change (assemble h N V).IsSymm
    apply Matrix.IsSymm.ext
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rfl
    · rfl
    · exact hs.apply i j
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hh.det_pos).ne'
  have hunit := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hM : Qᵀ * G * Q = diagBlocks (-N^2) h := by
    exact admFrame_metric (0 : ScalarModel.Four) (h := fun _ => h) (N := fun _ => N)
      (V := fun j _ => V j) hs
  have hInv : B * h = 1 := Matrix.nonsing_inv_mul _ hunit
  have hInv' : h * B = 1 := Matrix.mul_nonsing_inv _ hunit
  have hScaled : raise G ((-γ⁻¹) • T) = (-γ⁻¹) • raise G T := by
    simp only [raise, Matrix.mul_smul, Matrix.smul_mul]
  have hScaleContract (a : ℝ) (L P : Tensor) : contract (a • L) P = a * contract L P := by
    simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hCon : contract (raise G T) M = contract R Z := by
    rw [contract_raise_frame Q G T M (shiftFrame_isUnit_det V) hG hT, raise]
    have hG' : (Qᵀ * G * Q).IsSymm := by
      change (Qᵀ * G * Q)ᵀ = _
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG.eq, Matrix.mul_assoc]
    have hR : R.IsSymm := by
      change (Qᵀ * T * Q)ᵀ = Qᵀ * T * Q
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hT.eq, Matrix.mul_assoc]
    exact contract_cycles _ _ _ hG'.inv hR
  have hZ :
      Z = Matrix.of (Fin.cases (Fin.cases ((-N^2)⁻¹ * (-2 * N * dN) * (-N^2)⁻¹)
        (fun i => (-N^2)⁻¹ * dV i))
        fun i => Fin.cases (dV i * (-N^2)⁻¹) ((B * dH * B) i)) := by
    have hV : B *ᵥ (h *ᵥ dV) = dV := by rw [mulVec_mulVec, hInv, one_mulVec]
    have hV' : (h *ᵥ dV) ᵥ* B = dV := by
      rw [← show Bᵀ = B from hs.inv.eq, vecMul_transpose, hV]
    have hLeft : (diagBlocks (-N^2) h)⁻¹ * W =
        Matrix.of (Fin.cases (Fin.cases ((-N^2)⁻¹ * (-2 * N * dN))
          (fun i => (-N^2)⁻¹ * (h *ᵥ dV) i))
          fun i => Fin.cases (dV i) ((B * dH) i)) := by
      rw [diagBlocks_inv (neg_ne_zero.mpr (pow_ne_zero _ hn.ne')) hunit, show W = _ from hProbe]
      ext i j
      simp only [diagBlocks, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp only [Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add]
      · exact congrFun hV i
      · rfl
    change (Qᵀ * G * Q)⁻¹ * W * (Qᵀ * G * Q)⁻¹ = _
    rw [hM, hLeft, diagBlocks_inv (neg_ne_zero.mpr (pow_ne_zero _ hn.ne')) hunit]
    ext i j
    simp only [diagBlocks, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
    · rw [show (∑ i : Axis, (-N^2)⁻¹ * (h *ᵥ dV) i * h⁻¹ i j) =
        (-N^2)⁻¹ * ((h *ᵥ dV) ᵥ* B) j by
          simp only [vecMul, dotProduct, Finset.mul_sum, mul_assoc, B], hV']
    · rfl
  have hRS : R.IsSymm := by
    change (Qᵀ * T * Q)ᵀ = Qᵀ * T * Q
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hT.eq, Matrix.mul_assoc]
  have hDot : dot3 (h * D * h) (B * dH * B) = dot3 D dH := by
    rw [dot3_trace, dot3_trace, Matrix.transpose_mul, Matrix.transpose_mul, hs.eq]
    calc
      _ = (h * Dᵀ * (h * B) * dH * B).trace := by
        congr 1
        noncomm_ring
      _ = _ := by
        rw [hInv', Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  change R 0 0 = -N^2 * γ / (2 * v) * C ∧
    (∀ j : Axis, R 0 j.succ = -N * γ / (2 * v) * Cᵢ j) ∧
    ∀ i j : Axis, R i.succ j.succ = ((γ / (N * v)) • (h * D * h)) i j at hResidual
  obtain ⟨h00,h0i,hij⟩ := hResidual
  have hSpaceSum : (∑ i : Axis, ∑ j : Axis, R i.succ j.succ * Z i.succ j.succ) =
      (γ / (N * v)) * dot3 D dH := by
    simp_rw [hij, hZ]
    simp only [Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum, ← hDot]
    rfl
  have hPair : contract R Z =
      (γ / (N * v)) * (dot3 D dH + dN * C + ∑ i : Axis, dV i * Cᵢ i) := by
    unfold contract
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (n := 3) (f := fun j => R _ j * Z _ j), Finset.sum_add_distrib]
    rw [hSpaceSum, h00]
    simp only [hZ, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    have hMixed (i : Axis) : R i.succ 0 = -N * γ / (2 * v) * Cᵢ i :=
      (hRS.apply 0 i.succ).trans (h0i i)
    simp_rw [hMixed, h0i]
    have hTerm (i : Axis) : (-N * γ / (2 * v) * Cᵢ i) * ((-N^2)⁻¹ * dV i) =
        (γ / (2 * N * v)) * (dV i * Cᵢ i) := by
      field_simp
    simp_rw [hTerm, mul_comm (dV _) ((-N^2)⁻¹), hTerm, ← Finset.mul_sum]
    field_simp
    ring
  change contract (raise G ((-γ⁻¹) • T)) M * massElement G = _
  rw [hScaled, hScaleContract, hCon, hPair, show massElement G = N * v from
    massElement_assemble h N V hh hn]
  field_simp

end QG.Scalar.Geometry.ADM
