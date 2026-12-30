import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneBound

/-! Sum the classical cubic estimate over all annular assignments. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering.ParticleCalibration Canonical.BH.RegularFlow

set_option autoImplicit false

private theorem triple_product_sum {T : Type*} [Fintype T] (σ : Equiv.Perm (Fin 3))
    (x y z : T → ℝ) :
    (∑ s : Fin 3 → T, x (s (σ 0)) * y (s (σ 1)) * z (s (σ 2))) =
      (∑ t, x t) * (∑ t, y t) * (∑ t, z t) := by
  let F : Fin 3 → T → ℝ := ![x,y,z]
  calc
    _ = ∑ s : Fin 3 → T, ∏ i, F i (s (σ i)) := by simp [Fin.prod_univ_three, F]
    _ = ∑ s : Fin 3 → T, ∏ i, F i (s i) :=
      (Equiv.arrowCongr σ.symm (Equiv.refl T)).sum_comp (fun s => ∏ i, F i (s i))
    _ = ∏ i, ∑ t, F i t := by
      simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset Finset.univ F)
    _ = _ := by simp [Fin.prod_univ_three, F]

/-- The assignment sum is bounded by the sum of products of the two anchor
norm sums and the radius-weighted third norm sum in each slot ordering. -/
theorem orbit_calibration_triple_sum (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (W : Fin 3 → Index j → Amp),
      (∀ i t, Amplitude (W i t)) →
      let H (i : Fin 3) := ∑ t : Index j,
        if responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings then normAmp (W i t) else 0
      let U (i : Fin 3) := ∑ t : Index j,
        if responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j then
          Real.sqrt (radius t) * normAmp (W i t) else 0
      (∑ s : Fin 3 → Index j, ‖((assignedMask s).term c).form (fun i => coordinates 0 (W i (s i)))‖) ≤
        C * ∑ σ : Equiv.Perm (Fin 3), H (σ 0) * H (σ 1) * U (σ 2) := by
  obtain ⟨C, hC, hPlane⟩ := orbit_calibration_plane_bound c
  refine ⟨C, hC, ?_⟩
  intro j W hW H U
  let A (i : Fin 3) (t : Index j) :=
    if responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings then normAmp (W i t) else 0
  let B (i : Fin 3) (t : Index j) :=
    if responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j then
      Real.sqrt (radius t) * normAmp (W i t) else 0
  let p (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Index j) :=
    A (σ 0) (s (σ 0)) * A (σ 1) (s (σ 1)) * B (σ 2) (s (σ 2))
  have hA (i : Fin 3) (t : Index j) : 0 ≤ A i t :=
    ite_nonneg (Real.sqrt_nonneg _) le_rfl
  have hB (i : Fin 3) (t : Index j) : 0 ≤ B i t :=
    ite_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) le_rfl
  have hp (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Index j) : 0 ≤ p σ s :=
    mul_nonneg (mul_nonneg (hA _ _) (hA _ _)) (hB _ _)
  have hTerm (s : Fin 3 → Index j) :
      ‖((assignedMask s).term c).form (fun i => coordinates 0 (W i (s i)))‖ ≤
        C * ∑ σ, p σ s := by
    by_cases hs : responseCalibrationAssignmentSupported s
    · obtain ⟨σ, hσ⟩ := responseCalibration_assignment_supported_order s hs
      have hprod : Real.sqrt (radius (s (σ 2))) * ∏ i, normAmp (W i (s i)) = p σ s := by
        rw [← Equiv.prod_comp σ (fun i => normAmp (W i (s i))), Fin.prod_univ_three]
        simp only [p, A, B, ite_eq_left hσ.1, ite_eq_left hσ.2.1, ite_eq_left hσ.2.2]
        ring
      have h := hPlane j s σ hσ (fun i => W i (s i)) (fun i => hW i (s i))
      rw [mul_assoc C, hprod] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun τ _ => hp τ s) (Finset.mem_univ σ)) hC)
    · rw [orbit_calibration_plane_zero c s hs (fun i => W i (s i)) (fun i => hW i (s i)), norm_zero]
      exact mul_nonneg hC (Finset.sum_nonneg fun σ _ => hp σ s)
  have hFactor (σ : Equiv.Perm (Fin 3)) : (∑ s, p σ s) = H (σ 0) * H (σ 1) * U (σ 2) :=
    triple_product_sum σ (A (σ 0)) (A (σ 1)) (B (σ 2))
  calc
    _ ≤ ∑ s, C * ∑ σ, p σ s := Finset.sum_le_sum (fun s _ => hTerm s)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hFactor]

end QG.Scalar.Dynamics.Einstein
