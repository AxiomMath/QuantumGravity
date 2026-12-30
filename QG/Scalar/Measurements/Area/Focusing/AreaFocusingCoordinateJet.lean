import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives

/-! Algebra of a harmonic third-order jet on the screen at the first coordinate axis. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers

namespace QG.Scalar.Laboratory

private theorem firstAxis_norm : ‖(axis (0 : Axis) : Space3)‖ = 1 := by
  simp [axis]

private theorem firstAxis_zero : (axis (0 : Axis)) 0 = 1 := by simp [axis]
private theorem firstAxis_one : (axis (0 : Axis)) 1 = 0 := by simp [axis]
private theorem firstAxis_two : (axis (0 : Axis)) 2 = 0 := by simp [axis]

private theorem firstAxis_project :
    Project (axis (0 : Axis)) = (!![0,0,0;0,1,0;0,0,1] : Mat3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Project,kr,firstAxis_norm,firstAxis_zero,firstAxis_one,firstAxis_two]

private theorem axis_mk_zero (h : 0 < 3) : (⟨0,h⟩ : Axis) = 0 := rfl
private theorem axis_mk_one (h : 1 < 3) : (⟨1,h⟩ : Axis) = 1 := rfl
private theorem axis_mk_two (h : 2 < 3) : (⟨2,h⟩ : Axis) = 2 := rfl

private theorem firstAxis_tt (A : Mat3) :
    TTproject (axis (0 : Axis)) A =
      (!![0,0,0; 0,(A 1 1-A 2 2)/2,A 1 2; 0,A 2 1,(A 2 2-A 1 1)/2] : Mat3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [axis_mk_zero,axis_mk_one,axis_mk_two,TTproject,firstAxis_project,Matrix.mul_apply,Matrix.trace,Matrix.diag_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.of_apply,Matrix.head_cons,Matrix.tail_cons,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero] <;> ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
/-- Rotate the infinitesimal-rotation Hessian on the screen. Here `D a`
is the third-derivative slice with first index `a`, `H` is the
Hessian, and `g` is the gradient of a homogeneous harmonic function
of degree `l`, all at the first unit axis. -/
theorem focusingAngularJet_firstAxis (v : Space3) (l : ℝ)
    (g : Axis → ℝ) (H : Mat3) (D : Axis → Mat3)
    (hH : H.IsSymm) (hD : ∀ a, (D a).IsSymm)
    (hSwap : ∀ a i j, D a i j = D i a j)
    (hTr : ∀ a, (D a).trace = 0)
    (hRadD : D 0 = (l-2) • H) (hRadH : ∀ a, H 0 a = (l-1) * g a) :
    let n := axis (0 : Axis)
    crossMatrix n * TTproject n
      ((∑ a : Axis, (crossMatrix v *ᵥ (fun i => n i)) a • D a) +
        (crossMatrix v)ᵀ * H + H * crossMatrix v) =
      (l * v 0) • TTproject n H - TTproject n (∑ a : Axis, v a • D a) -
        (l*(l-1)/2) • TTproject n (vecMulVec (fun i => v i) g + vecMulVec g (fun i => v i)) := by
  dsimp only
  have hH21 : H 2 1 = H 1 2 := hH.apply 1 2
  have hH10 : H 1 0 = H 0 1 := hH.apply 0 1
  have hH20 : H 2 0 = H 0 2 := hH.apply 0 2
  have hD112 : D 1 2 1 = D 1 1 2 := (hD 1).apply 1 2
  have hD212 : D 2 2 1 = D 2 1 2 := (hD 2).apply 1 2
  have hD211 : D 2 1 1 = D 1 1 2 := (hSwap 2 1 1).trans hD112
  have hD122 : D 2 1 2 = D 1 2 2 := (hSwap 1 2 2).symm
  have hDtrace1 : D 1 2 2 = -((l-2) * H 0 1 + D 1 1 1) := by
    have he : D 1 0 0 = (l-2) * H 0 1 := by
      rw [hSwap 1 0 0,hRadD,Matrix.smul_apply,smul_eq_mul,hH10]
    have ht := hTr 1
    simp only [Matrix.trace, Matrix.diag_apply,Fin.sum_univ_three,he] at ht
    linarith
  have hDtrace2 : D 2 2 2 = -((l-2) * H 0 2 + D 1 1 2) := by
    have he : D 2 0 0 = (l-2) * H 0 2 := by
      rw [hSwap 2 0 0,hRadD,Matrix.smul_apply,smul_eq_mul,hH20]
    have ht := hTr 2
    simp only [Matrix.trace, Matrix.diag_apply,Fin.sum_univ_three,he,hD211] at ht
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [axis_mk_zero,axis_mk_one,axis_mk_two,firstAxis_tt,firstAxis_zero,firstAxis_one,firstAxis_two,
      crossMatrix,Matrix.mul_apply,Matrix.mulVec,dotProduct,vecMulVec_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.of_apply,Matrix.head_cons,Matrix.tail_cons,
      hH21,hH10,hH20,hD112,hD212,hD211,hD122,hDtrace1,hDtrace2,hRadD,hRadH,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero] <;> ring

end QG.Scalar.Laboratory
