import QG.Scalar.Scattering.Trees.Vertices.CoeffMonomial
import QG.Scalar.Scattering.Trees.Vertices.CoeffProduct
import QG.Scalar.Scattering.Trees.Vertices.CoeffSpatial

/-! Square-free coefficients of the scalar gradient product and tensor contraction. -/

noncomputable section
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each entry of the gradient product is a subset convolution of differentiated
scalar coefficients. -/
theorem coefficient_gradProduct (A : Finset ι) {v : (ι → ℝ) → PlaneField} {X : Four}
    (h : ContDiffAt ℝ ∞ (Function.uncurry v) (0, X)) (i j : Index) :
    coefficient A (fun t => gradProduct (v t) X) i j =
      ∑ B ∈ A.powerset,
        complexD (fun Y => coefficient B (fun t => (v t Y).2)) i X *
          complexD (fun Y => coefficient (A \ B) (fun t => (v t Y).2)) j X := by
  let φ (t : ι → ℝ) (Y : Four) := (v t Y).2
  have hφ : ContDiffAt ℝ ∞ (Function.uncurry φ) (0, X) := h.snd
  have hd (a : Index) : ContDiffAt ℝ ∞ (fun t => complexD (φ t) a X) 0 :=
    (smooth_complexD hφ a).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hgrad : ContDiffAt ℝ ∞ (fun t => gradProduct (v t) X) 0 :=
    smooth_matrix_of fun a b => (hd a).mul (hd b)
  let L : CTensor →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  calc
    _ = coefficient A (fun t => complexD (φ t) i X * complexD (φ t) j X) :=
      (coefficient_clm L A hgrad).symm
    _ = _ := by
      rw [coefficient_mul A (hd i) (hd j)]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [coefficient_complexD B φ i hφ, coefficient_complexD (A \ B) φ j hφ]

/-- Tensor contraction sums the subset convolution of corresponding entries. -/
theorem coefficient_traceWith (A : Finset ι) {g T : (ι → ℝ) → CTensor}
    (hg : ContDiffAt ℝ ∞ g 0) (hT : ContDiffAt ℝ ∞ T 0) :
    coefficient A (fun t => traceWith (g t) (T t)) =
      ∑ i : Index, ∑ j : Index, ∑ B ∈ A.powerset,
        coefficient B g i j * coefficient (A \ B) T i j := by
  have hprod (i j : Index) : ContDiffAt ℝ ∞ (fun t => g t i j * T t i j) 0 :=
    (smooth_matrix_entry hg i j).mul (smooth_matrix_entry hT i j)
  unfold traceWith
  rw [coefficient_sum A Finset.univ _ (fun i _ => ContDiffAt.sum fun j _ => hprod i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefficient_sum A Finset.univ _ (fun j _ => hprod i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coefficient_mul A (smooth_matrix_entry hg i j) (smooth_matrix_entry hT i j)]
  refine Finset.sum_congr rfl fun B _ => ?_
  let L : CTensor →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact congrArg₂ (· * ·) (coefficient_clm L B hg) (coefficient_clm L (A \ B) hT)

end QG.Scalar.Scattering
