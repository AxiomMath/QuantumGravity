import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScreenDerivative
import QG.Geometry.Constraints.Variations

/-! Polar splitting of the weighted Euclidean Fourier derivative. -/

noncomputable section
open scoped Classical ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel

/-- The three rotation fields in the same order as the angular
energy estimate. -/
def radialMeshRotationDirection (k : Space3) (a : Fin 3) : Space3 :=
  ![k 0 • axis 1 - k 1 • axis 0, k 0 • axis 2 - k 2 • axis 0,
    k 1 • axis 2 - k 2 • axis 1] a

/-- The Euclidean frequency weight splits exactly into its Euler
derivative and the three coordinate-plane rotation derivatives. -/
theorem radialMeshCartesianDerivative_sq (k : Space3) (D : Space3 →L[ℝ] ℂ) :
    ‖k‖ ^ 2 * ∑ i : Axis, ‖D (axis i)‖ ^ 2 =
      ‖D k‖ ^ 2 + ∑ a, ‖D (radialMeshRotationDirection k a)‖ ^ 2 := by
  have hK : k = ∑ i, k i • axis i := (QG.Geometry.axis_sum k).symm
  have hD : D k = ∑ i, k i • D (axis i) := by
    nth_rw 1 [hK]
    simp only [map_sum, map_smul]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  change _ = ‖_‖ ^ 2 + (‖D (k 0 • axis 1 - k 1 • axis 0)‖ ^ 2 +
    ‖D (k 0 • axis 2 - k 2 • axis 0)‖ ^ 2 + ‖D (k 1 • axis 2 - k 2 • axis 1)‖ ^ 2)
  rw [hD, Fin.sum_univ_three]
  simp only [map_sub, map_smul, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  ring

end QG.Scalar.Geometry
