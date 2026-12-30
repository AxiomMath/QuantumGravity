import QG.Scalar.BlackHoles.Records.Memory.Schmidt
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! The finite Choi operator on a split with an arbitrary right Hilbert space. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Records

set_option autoImplicit false

variable {α : Type} [Fintype α] {K R : Hilbert}

/-- The Choi operator of the pull on the register and its source Hilbert space. -/
def stationChoi (J : Split (Register α) K R) (D : Channel K (Register α)) : Op R :=
  ∑ i : α, ∑ j : α, J.left.pull (mu i j) * J.right.pull (D.pull (mu i j))

theorem stationChoi_entry (J : Split (Register α) K R) (D : Channel K (Register α))
    (i j : α) (u v : K.E) :
    ⟪J.pair (ket i) u, stationChoi J D (J.pair (ket j) v)⟫_ℂ =
      ⟪u, D.pull (mu i j) v⟫_ℂ := by
  simp only [stationChoi, sum_apply, inner_sum,
    mul_apply_eq_comp, J.second, J.first, J.inner]
  calc
    _ = ∑ a : α, ∑ b : α,
        if i = a then if j = b then ⟪u, D.pull (mu a b) v⟫_ℂ else 0 else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [ketEntry a b i j, ite_and]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by
      simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, Finset.sum_const_zero]

private theorem stationChoi_matrixPositive (e : α ≃ Fin (Fintype.card α)) :
    MatrixPositive (H := Register α) (fun i j => mu (e.symm i) (e.symm j)) := by
  intro v
  let z (i : Fin (Fintype.card α)) : ℂ := ⟪ket (e.symm i), v i⟫_ℂ
  have hentry (i j : Fin (Fintype.card α)) :
      ⟪v i, mu (e.symm i) (e.symm j) (v j)⟫_ℂ = star (z i) * z j := by
    rw [mu, outer, InnerProductSpace.rankOne_apply, inner_smul_right]
    exact mul_comm _ _ |>.trans (congrArg (fun a : ℂ => a * z j) (inner_conj_symm _ _).symm)
  simp only [hentry, ← Finset.mul_sum, ← Finset.sum_mul]
  change 0 ≤ (∑ i, starRingEnd ℂ (z i)) * ∑ i, z i
  rw [← map_sum]
  exact star_mul_self_nonneg _

theorem stationChoi_nonneg (J : Split (Register α) K R) (D : Channel K (Register α)) :
    0 ≤ stationChoi J D := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro w
  let v (i : α) := schmidtSlice J w (ket i)
  let e := Fintype.equivFin α
  have h := D.cp _ _ (stationChoi_matrixPositive e) (fun i => v (e.symm i))
  have hw : 0 ≤ ⟪w, stationChoi J D w⟫_ℂ := calc
    0 ≤ ∑ i : Fin (Fintype.card α), ∑ j : Fin (Fintype.card α),
        ⟪v (e.symm i), D.pull (mu (e.symm i) (e.symm j)) (v (e.symm j))⟫_ℂ := h
    _ = ∑ i : α, ∑ j : α, ⟪v i, D.pull (mu i j) (v j)⟫_ℂ := by
      refine Fintype.sum_equiv e.symm _ _ fun i => ?_
      exact Fintype.sum_equiv e.symm _ _ fun j => rfl
    _ = ⟪w, stationChoi J D w⟫_ℂ := by
      have hv : w = ∑ i : α, J.pair (ket i) (v i) :=
        schmidtSlice_reconstruct J (EuclideanSpace.basisFun α ℂ) w
      rw [hv]
      simp only [map_sum, sum_inner, inner_sum, stationChoi_entry]
      exact Finset.sum_comm
  have hw' : 0 ≤ ⟪stationChoi J D w, w⟫_ℂ := by
    rw [← inner_conj_symm (stationChoi J D w) w]
    rw [Complex.nonneg_iff] at hw ⊢
    refine ⟨hw.1, ?_⟩
    rw [Complex.conj_im, ← hw.2, neg_zero]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hw'
  exact ⟨Complex.ext rfl (by simp [him]), hre⟩

end QG.Scalar.Measurements.Stations
