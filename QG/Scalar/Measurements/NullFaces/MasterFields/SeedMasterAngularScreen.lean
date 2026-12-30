import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxScreen

/-! Recovery of both trace-free angular rows from one off-diagonal equation in every frame. -/

noncomputable section

open Matrix QG.ScalarModel
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Laboratory

open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private frameMatrix frameMatrix_mul_transpose pullScreen pullScreen_dot3
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance
open private seedFluxScreen_apply seedFluxScreen_matrix seedFluxScreen_matrix_of_tt
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxScreen

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem seedMaster_frame {s t : ℝ} (h : s^2+t^2=1) :
    ∃ R : Space3 ≃ₗᵢ[ℝ] Space3, R (axis 0) = axis 0 ∧
      R (axis 1) = s • axis 1 + t • axis 2 ∧ R (axis 2) = -t • axis 1 + s • axis 2 := by
  let W : Axis → Space3 := ![axis 0,s • axis 1+t • axis 2,-t • axis 1+s • axis 2]
  let F := EuclideanSpace.basisFun Axis ℝ
  have hF (i : Axis) : F i = axis i := by simp [F,axis]
  have hW : Orthonormal ℝ W := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      norm_num [W,dotProduct,Fin.sum_univ_three,axis,
        PiLp.single_apply] <;> nlinarith only [h]
  have hcard : Fintype.card Axis = Module.finrank ℝ Space3 := by simp [Space3]
  let E := OrthonormalBasis.mk hW (hW.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hE : ⇑E = W := OrthonormalBasis.coe_mk ..
  let R := F.equiv E (Equiv.refl Axis)
  have hR (i : Axis) : R (axis i) = W i := by
    rw [← hF,show R (F i) = E i from OrthonormalBasis.equiv_apply_basis ..,hE]
  exact ⟨R,hR 0,hR 1,hR 2⟩

/-- Testing the mixed angular component in every orthonormal frame
determines the contraction against any symmetric trace-free screen tensor. -/
theorem seedMaster_screen_zero {n : Space3} (hn : ‖n‖ = 1) (A T : Mat3)
    (hT : Tᵀ = T) (htt : TTproject n T = T)
    (h : ∀ O : Space3 ≃ₗᵢ[ℝ] Space3, O (axis 0) = n →
      (∑ i : Axis, ∑ j : Axis, O (axis 1) i * A i j * O (axis 2) j) = 0) :
    dot3 A T = 0 := by
  obtain ⟨E,hE⟩ := basis_at_direction n hn
  let F := EuclideanSpace.basisFun Axis ℝ
  let O := F.equiv E (Equiv.refl Axis)
  have hO : O (axis 0) = n := by
    have hF : F 0 = axis 0 := by simp [F,axis]
    rw [← hF,show O (F 0) = E 0 from OrthonormalBasis.equiv_apply_basis ..,hE]
  let C := pullScreen (frameMatrix O) A
  have hR (s t : ℝ) (hs : s^2 + t^2 = 1) :
      -s*t*C 1 1 + s*s*C 1 2 - t*t*C 2 1 + t*s*C 2 2 = 0 := by
    obtain ⟨R,h₀,h₁,h₂⟩ := seedMaster_frame hs
    have hRot := h (R.trans O) (by simp [h₀,hO])
    simp only [LinearIsometryEquiv.trans_apply,h₁,h₂,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul] at hRot
    rw [← hRot]
    simp only [C,seedFluxScreen_apply,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h12 : C 1 2 = 0 := (seedFluxScreen_apply O A 1 2).trans (h O hO)
  have h21 : C 2 1 = 0 := by linarith only [hR 0 1 (by norm_num)]
  have hdiag : C 1 1 = C 2 2 := by linarith only [hR (3/5) (4/5) (by norm_num),h12,h21]
  have hTT : TTproject (O (axis 0)) T = T := by rw [hO,htt]
  rw [← pullScreen_dot3 (frameMatrix_mul_transpose O) A T,seedFluxScreen_matrix_of_tt O hTT hT]
  change dot3 C _ = _
  simp [dot3,Fin.sum_univ_three,seedFluxScreen_matrix,h12,h21,hdiag]

end QG.Scalar.Laboratory
