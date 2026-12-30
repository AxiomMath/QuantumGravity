import QG.ScalarModel.Observables

/-! The squared area of the parallelogram of two physical momenta. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

def planeGram (k d : Space3) : ℝ := ‖k‖^2 * ‖d‖^2 - ⟪k, d⟫_ℝ^2

theorem planeGram_continuous : Continuous (fun p : Space3 × Space3 => planeGram p.1 p.2) := by
  unfold planeGram
  fun_prop

theorem planeGram_isometry (J : Space3 ≃ₗᵢ[ℝ] Space3) (k d : Space3) :
    planeGram (J k) (J d) = planeGram k d := by
  rw [planeGram, J.norm_map, J.norm_map, J.inner_map_map]
  rfl

theorem planeGram_closing (k d : Space3) : planeGram (-k-d) d = planeGram k d := by
  have hNorm : ‖-k-d‖^2 = ‖k‖^2 + 2 * ⟪k, d⟫_ℝ + ‖d‖^2 := by
    rw [show -k-d = -(k+d) by abel, norm_neg, norm_add_sq_real]
  have hInner : ⟪-k-d, d⟫_ℝ = -⟪k, d⟫_ℝ - ‖d‖^2 := by
    rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq]
  rw [planeGram, hNorm, hInner, planeGram]
  ring

end QG.Scalar.Measurements.Area.Exterior
