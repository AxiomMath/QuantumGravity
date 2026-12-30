import QG.Scalar.BlackHoles.Microscopic.Residence.ContactAddresses
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The exact normalized trace of a nonzero emitted word can be computed
before drawing any level mixer. This retains every residual coordinate. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical InnerProductSpace Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

private theorem row_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (a : ι → ℂ) :
    (∑ j, ‖∑ i, a i * U i j‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  let A := Uᵀ
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hA : Aᴴ * A = 1 := by
    have h := congrArg Matrix.transpose hU'
    simpa only [A, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose] using h
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have hL : L.adjoint * L = 1 := by
    change star L * L = 1
    rw [← map_star, ← map_mul]
    have hstar : star A * A = 1 := hA
    rw [hstar, map_one]
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 a
  have hLv : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [← L.adjoint_inner_right]
    have h := DFunLike.congr_fun hL v
    change L.adjoint (L v) = v at h
    rw [h]
  rw [show L v = WithLp.toLp 2 (A *ᵥ a) from Matrix.toEuclideanCLM_toLp A a,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hLv
  simpa [v, A, Matrix.mulVec_eq_sum, dotProduct, mul_comm] using hLv

/-- Exact word transition trace, conditional only on the canonical Gates.
The trace identity is independent of the choice of the mixer at this level. -/
theorem transition_unmixed {s : IdleLaw.Setting} {F : Barrier} {d : Mesh s}
    (g : Gates F d) (m : ℕ) (hm : main d m ∨ lowRange d m) (α : IdleLaw.Word)
    (hα : α ≠ 0) :
    transition g m α =
      (∑ r : Fin (dimension d m), ∑ k : Fin (dimension d (m - index α)),
        ‖IdleLaw.amplitude g.slots F m r.val (m - index α, k.val, α)‖ ^ 2) /
          dimension d m := by
  unfold transition
  congr 1
  rw [Finset.sum_comm]
  calc
    (∑ k : Fin (dimension d (m - index α)), ∑ j : Fin (dimension d m),
      ‖g.C (m - index α, k.val, α) (m, j.val, 0)‖ ^ 2) =
      ∑ k : Fin (dimension d (m - index α)), ∑ r : Fin (dimension d m),
        ‖IdleLaw.amplitude g.slots F m r.val (m - index α, k.val, α)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [g.positive m hm _ (m - index α, k.val, α) hα]
      exact row_norm_sq (g.mix m) (g.one m) _
    _ = _ := Finset.sum_comm

end QG.Scalar.Microscopic
