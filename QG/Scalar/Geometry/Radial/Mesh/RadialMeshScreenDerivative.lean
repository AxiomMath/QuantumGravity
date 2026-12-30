import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! The order-zero screen projection and its degree-minus-one
derivative have absolute bounds in the actual Cartesian coordinates. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson.TensorTests

open private plane momentumSquare tensorCoeff from QG.Boson.TensorTests.Screen

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048

private theorem plane_scale (k : Space3) {r : ℝ} (hr : r ≠ 0) (i j : Axis) :
    plane (r • k) i j = plane k i j := by
  have hM : momentumSquare (r • k) = r ^ 2 * momentumSquare k := by
    unfold momentumSquare
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have h := show momentumSquare k = ‖k‖ ^ 2 by
    exact (EuclideanSpace.real_norm_sq_eq k).symm
  by_cases hk : k = 0
  · subst k
    simp
  unfold plane
  simp only [PiLp.smul_apply, smul_eq_mul, hM]
  field_simp [hr, h, norm_ne_zero_iff.mpr hk]

theorem radialMeshScreen_scale (a b : Component) (k : Space3) {r : ℝ} (hr : r ≠ 0) :
    screenCoordinate a (r • k) b = screenCoordinate a k b := by
  rcases a with ⟨a, a'⟩ | a <;> rcases b with ⟨b, b'⟩ | b
  · by_cases hk : k = 0
    · simp [hk]
    · simp [screenCoordinate, smul_ne_zero hr hk, hk, tensorCoeff, plane_scale k hr]
  all_goals rfl

private theorem sphereScreen_fderiv_continuousOn (a b : Component) :
    ContinuousOn (fun k => ‖fderiv ℝ (fun q => screenCoordinate a q b) k‖)
      (Metric.sphere (0 : Space3) 1) := by
  let V := ({(0 : Space3)}ᶜ : Set Space3)
  have hC : ContDiffOn ℝ 1 (fun q => screenCoordinate a q b) V := by
    intro k hk
    exact ((contDiffAt_screenCoordinate a b (mem_compl_singleton_iff.mp hk)).of_le
      (by simp)).contDiffWithinAt
  refine (hC.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).norm.mono ?_
  intro k hk
  exact mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp
    (show ‖k‖ ≠ 0 by rw [mem_sphere_zero_iff_norm.mp hk]; norm_num))

/-- Uniformly in every Cartesian input and output component, one
momentum weight cancels the derivative singularity exactly. -/
theorem radialMeshScreen_weighted_fderiv_bound :
    ∃ C ≥ (0 : ℝ), ∀ a b : Component, ∀ k : Space3, k ≠ 0 →
      ‖k‖ * ‖fderiv ℝ (fun q => screenCoordinate a q b) k‖ ≤ C := by
  have hExists (a b : Component) : ∃ C ≥ (0 : ℝ), ∀ n ∈ Metric.sphere (0 : Space3) 1,
      ‖fderiv ℝ (fun q => screenCoordinate a q b) n‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : Space3) 1).image_of_continuousOn
      (sphereScreen_fderiv_continuousOn a b)).bddAbove
    exact ⟨max 0 C, le_max_left _ _, fun n hn => (hC ⟨n, hn, rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hS using hExists
  let C := ∑ a : Component, ∑ b : Component, B a b
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hB a b
  refine ⟨C, hC, fun a b k hk => ?_⟩
  let r := ‖k‖
  let n := r⁻¹ • k
  have hr : 0 < r := norm_pos_iff.mpr hk
  have hn : n ∈ Metric.sphere (0 : Space3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have he : r • n = k := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hF : fderiv ℝ (fun q => screenCoordinate a q b) n =
      r • fderiv ℝ (fun q => screenCoordinate a q b) k := by
    have hh : (fun q => screenCoordinate a (r • q) b) = fun q => screenCoordinate a q b :=
      funext fun q => radialMeshScreen_scale a b q hr.ne'
    have hd := fderiv_comp_smul (f := fun q => screenCoordinate a q b) (x := n) r
    rwa [hh, he] at hd
  calc
    _ = ‖fderiv ℝ (fun q => screenCoordinate a q b) n‖ := by
      rw [hF, norm_smul, Real.norm_of_nonneg hr.le]
    _ ≤ B a b := hS a b n hn
    _ ≤ C := (Finset.single_le_sum (fun u _ => hB a u) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hB u v) (Finset.mem_univ a))

end QG.Scalar.Geometry
