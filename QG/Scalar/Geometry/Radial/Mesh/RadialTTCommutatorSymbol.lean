import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScreenDerivative

/-! The Fourier kernel bound for a single spatial derivative across the
Cartesian scalar plus transverse-traceless screen projection. -/

noncomputable section
open Set Metric
namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Boson.TensorTests

set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

private theorem radial_screen_coordinate_norm_le_one (k : Space3) (a b : Component) :
    ‖screenCoordinate a k b‖ ≤ 1 := by
  let e : Fibre := fun i => if i = a then 1 else 0
  have he : radialMeshFibreProjection k e b = screenCoordinate a k b := by
    simp [radialMeshFibreProjection, e, ite_mul]
  have heNorm : (∑ i, ‖e i‖ ^ 2) = 1 := by
    simp [e, apply_ite, ite_pow]
  have hsq : ‖screenCoordinate a k b‖ ^ 2 ≤ 1 := by
    rw [← he, ← heNorm]
    exact (Finset.single_le_sum
      (f := fun i => ‖radialMeshFibreProjection k e i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (radialMeshFibreProjection_sum_norm_sq_le k e)
  nlinarith [norm_nonneg (screenCoordinate a k b)]

/-- Either frequency can carry the derivative weight. This holds even at
zero frequency, with the actual Cartesian zero-frequency convention. -/
theorem radial_screen_difference_weighted :
    ∃ C ≥ (0 : ℝ), ∀ (a b : Component) (k l : Space3),
      ‖k‖ * ‖screenCoordinate a k b - screenCoordinate a l b‖ ≤ C * ‖k-l‖ ∧
      ‖l‖ * ‖screenCoordinate a k b - screenCoordinate a l b‖ ≤ C * ‖k-l‖ := by
  obtain ⟨B, hB, hGrad⟩ := radialMeshScreen_weighted_fderiv_bound
  let C := max 4 (2 * B)
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hOne (a b : Component) (k l : Space3) :
      ‖k‖ * ‖screenCoordinate a k b - screenCoordinate a l b‖ ≤ C * ‖k-l‖ := by
    by_cases hFar : ‖k‖ / 2 ≤ ‖k-l‖
    · calc
        _ ≤ ‖k‖ * (1 + 1) := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (radial_screen_coordinate_norm_le_one k a b)
            (radial_screen_coordinate_norm_le_one l a b))) (norm_nonneg _)
        _ ≤ 4 * ‖k-l‖ := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · have hNear : ‖k - l‖ < ‖k‖ / 2 := lt_of_not_ge hFar
      have hk : 0 < ‖k‖ := by linarith only [hNear, norm_nonneg (k-l)]
      let S := closedBall k (‖k‖ / 2)
      let F := fun q => screenCoordinate a q b
      have hlS : l ∈ S := by
        change l ∈ closedBall k (‖k‖ / 2)
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hNear.le
      have hkS : k ∈ S := mem_closedBall_self (half_pos hk).le
      have hLower (x : Space3) (hx : x ∈ S) : ‖k‖ / 2 ≤ ‖x‖ := by
        change x ∈ closedBall k (‖k‖ / 2) at hx
        rw [mem_closedBall, dist_eq_norm] at hx
        have ht : ‖k‖ ≤ ‖x‖ + ‖x-k‖ := by
          simpa only [norm_sub_rev k x] using norm_le_insert' k x
        linarith
      have hNZ (x : Space3) (hx : x ∈ S) : x ≠ 0 :=
        norm_pos_iff.mp ((half_pos hk).trans_le (hLower x hx))
      have hLip := (convex_closedBall k (‖k‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
        (f := F) (C := (2 * B) / ‖k‖)
        (fun x hx => (contDiffAt_screenCoordinate a b (hNZ x hx)).differentiableAt (by simp))
        (fun x hx => by
          have h := hGrad a b x (hNZ x hx)
          apply (le_div_iff₀ hk).mpr
          nlinarith only [h, hLower x hx, norm_nonneg (fderiv ℝ F x)])
        hlS hkS
      calc
        _ ≤ ‖k‖ * ((2 * B) / ‖k‖ * ‖k-l‖) := mul_le_mul_of_nonneg_left hLip hk.le
        _ = (2 * B) * ‖k-l‖ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨C, hC, fun a b k l => ⟨hOne a b k l, ?_⟩⟩
  simpa only [norm_sub_rev (screenCoordinate a l b) (screenCoordinate a k b),
    norm_sub_rev l k] using hOne a b l k

/-- The input-frequency derivative in the literal order-zero screen
commutator is paid by one derivative of the coefficient kernel. -/
theorem radial_screen_commutator_integrand_bound :
    ∃ C ≥ (0 : ℝ), ∀ (d : Space3 → ℂ) (a b : Component) (i : Axis) (k l : Space3),
      ‖(screenCoordinate a k b - screenCoordinate a l b) *
        (l i : ℂ) * d (k-l)‖ ≤ C * (‖k-l‖ * ‖d (k-l)‖) := by
  obtain ⟨C, hC, h⟩ := radial_screen_difference_weighted
  refine ⟨C,hC,fun d a b i k l => ?_⟩
  rw [norm_mul, norm_mul, Complex.norm_real]
  have hCoord : ‖l i‖ ≤ ‖l‖ := PiLp.norm_apply_le _ _
  calc
    _ ≤ (‖screenCoordinate a k b - screenCoordinate a l b‖ * ‖l‖) * ‖d (k-l)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoord (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_comm _ ‖l‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h a b k l).2 (norm_nonneg _)

end QG.Scalar.Geometry
