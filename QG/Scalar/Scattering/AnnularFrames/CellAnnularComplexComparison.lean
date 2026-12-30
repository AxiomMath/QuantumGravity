import QG.Scalar.Scattering.AnnularFrames.CellAnnularOrthogonalComparison
import Mathlib.Analysis.Complex.Basic

/-! Complex comparison preserving common real symmetries. -/

noncomputable section

namespace QG.Scalar.Scattering.AnnularFrame

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
  [InnerProductSpace ℝ H] [InnerProductSpace ℝ K]
  [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K]
  [CompleteSpace H] [CompleteSpace K]

private def realRestriction (f : H →ₗᵢ[ℂ] K) : H →ₗᵢ[ℝ] K where
  toLinearMap := f.toLinearMap.restrictScalars ℝ
  norm_map' := f.norm_map

private def multiplyI (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (LinearEquiv.smulOfUnit (M := E) (Units.mk0 Complex.I Complex.I_ne_zero)).restrictScalars ℝ
  norm_map' x := by
    change ‖Complex.I • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_I, one_mul]

variable (f : H →ₗᵢ[ℂ] K) (g : K →ₗᵢ[ℂ] H)

private theorem comparison_smul_I (x : H) :
    orthogonalComparison (realRestriction f) (realRestriction g) (Complex.I • x) =
      Complex.I • orthogonalComparison (realRestriction f) (realRestriction g) x :=
  orthogonalComparison_intertwines (realRestriction f) (realRestriction g)
    (multiplyI H) (multiplyI K) (fun y => f.map_smul Complex.I y) (fun y => g.map_smul Complex.I y) x

/-- The equivariant orthogonal comparison for mutual complex embeddings is
complex-linear as it intertwines multiplication by `i`. -/
def complexOrthogonalComparison : H ≃ₗᵢ[ℂ] K := by
  let C := orthogonalComparison (realRestriction f) (realRestriction g)
  exact
    { toEquiv := C.toEquiv
      map_add' := C.map_add
      map_smul' := fun a x => by
        change C (a • x) = a • C x
        calc
          C (a • x) = C (a.re • x + a.im • (Complex.I • x)) := by
            congr 1
            conv_lhs => rw [← Complex.re_add_im a]
            have he (r : ℝ) (y : H) : (r : ℂ) • y = r • y := algebraMap_smul ℂ r y
            simp only [add_smul, mul_smul, he]
          _ = a.re • C x + a.im • (Complex.I • C x) := by
            rw [map_add, map_smul, map_smul, comparison_smul_I f g x]
          _ = a • C x := by
            conv_rhs => rw [← Complex.re_add_im a]
            have he (r : ℝ) (y : K) : (r : ℂ) • y = r • y := algebraMap_smul ℂ r y
            simp only [add_smul, mul_smul, he]
      norm_map' := C.norm_map }

/-- The complex unitary comparison intertwines common real orthogonal
actions, including antiunitary conjugations. -/
theorem complexOrthogonalComparison_intertwines
    (A : H ≃ₗᵢ[ℝ] H) (B : K ≃ₗᵢ[ℝ] K)
    (hf : ∀ x, f (A x) = B (f x)) (hg : ∀ y, g (B y) = A (g y)) (x : H) :
    complexOrthogonalComparison f g (A x) = B (complexOrthogonalComparison f g x) :=
  orthogonalComparison_intertwines (realRestriction f) (realRestriction g) A B hf hg x

end QG.Scalar.Scattering.AnnularFrame
