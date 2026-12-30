import QG.Boson.TensorTests
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen

/-! Componentwise approximation after applying all Cartesian screen projections. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests

open private screenCoordinate_conj screenCoordinate_symmetric
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private screenCoordinate_norm_le from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen

/-- The ordered wave is recovered by the screen projections almost
everywhere, so projecting a componentwise approximation costs at most
the number of spin coordinates. -/
theorem late_screen_recover {n : ℕ} {u v : Sector n} {D : ℝ}
    (hu : Ordered u) (he : ∀ k i, ‖u k i - v k i‖ ≤ D) :
    ∀ᵐ k ∂volume, ∀ i,
      ‖u k i - ∑ j : Spins n, v k j * ∏ l, screenCoordinate (j l) (k l) (i l)‖ ≤
        (Fintype.card (Spins n) : ℝ) * D := by
  filter_upwards [ae_all_iff.2 fun l : Fin n => Measure.ae_eval_ne (fun _ => volume) l (0 : Space3),
    hu.2] with k hk hScreen i
  let W (j : Spins n) := ∏ l, screenCoordinate (j l) (k l) (i l)
  have hRecover : (∑ j, u k j * W j) = u k i := by
    rw [← sum_coordinate_products k i (u k) hk hScreen]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (u k j)]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by
      rw [screenCoordinate_conj, screenCoordinate_symmetric (j l) (i l) (k l)]
  have hWeight (j : Spins n) : ‖W j‖ ≤ 1 := by
    rw [show W j = ∏ l, screenCoordinate (j l) (k l) (i l) from rfl, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun l _ => screenCoordinate_norm_le (k l) (j l) (i l))
  change ‖u k i - ∑ j, v k j * W j‖ ≤ _
  rw [← hRecover, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _j : Spins n, D := norm_sum_le_of_le _ (fun j _ => by
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hWeight j)).trans (he k j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Scattering
