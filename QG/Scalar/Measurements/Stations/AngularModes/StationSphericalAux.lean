import QG.Scalar.Geometry.Radial.Evolution.RadialSmallChart
import QG.Scalar.Geometry.Dirichlet.FieldMargins

/-! A uniform auxiliary radius under physical orthogonal rotation. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.SmallBranch
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private rotateSmallSlots realizeAux_rotateSmallSlots from QG.Scalar.Geometry.Radial.Evolution.RadialSmallChart
open private rotation_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
open private rotation_axis_entry_bound from QG.Scalar.Geometry.Radial.Evolution.RadialDirichletRotation
open private auxiliary_norm_le_of_slot_bound from QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
open private norm_slot_le from QG.Scalar.Geometry.Dirichlet.FieldMargins

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem rotateSmallSlots_norm_bound (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {D : ℝ} (hD : 0 ≤ D) (hU : ‖dirichletRotate U 2‖ ≤ D) (p : Auxiliary 2) :
    ‖assembleAux (rotateSmallSlots U p)‖ ≤ (max 1 ‖assembleVector‖ * (3 * D)) * ‖p‖ := by
  have hPull (q : AuxiliarySlot) : ‖dirichletRotate U 2 (slot q p)‖ ≤ D * ‖p‖ :=
    ((dirichletRotate U 2).le_of_opNorm_le hU _).trans
      (mul_le_mul_of_nonneg_left (norm_slot_le p q) hD)
  rw [mul_assoc (max 1 ‖assembleVector‖), mul_assoc (3 : ℝ)]
  apply auxiliary_norm_le_of_slot_bound _ (by positivity)
  rintro ⟨b, _ | i⟩
  · rw [slot_assembleAux, rotateSmallSlots]
    exact (hPull (b, none)).trans (by linarith [mul_nonneg hD (norm_nonneg p)])
  · rw [slot_assembleAux, rotateSmallSlots]
    calc
      _ ≤ ∑ _ : Axis, D * ‖p‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (rotation_axis_entry_bound U j i)).trans
          (hPull (b, some j))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem stationSpherical_aux :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : Constants} {y : Amp} {a : Aux} {R : ℝ},
      Energy.Stationary c y 0 a → SmallBranch.smallAux R a →
      ∀ U : Space3 ≃ₗᵢ[ℝ] Space3,
        SmallBranch.smallAux (K * R) (rotatedAux U a) := by
  obtain ⟨C, hC, hRecover⟩ := exists_auxiliary_of_stationary
  obtain ⟨D, _, hRotate⟩ := dirichletRotate_uniform_opNorm 2
  let B : ℝ := max 1 ‖assembleVector‖ * (3 * max 1 D)
  let N : ℝ := Fintype.card AuxCoordinate
  have hB : 0 < B := by
    unfold B
    positivity
  have hN : 0 < N := by
    have : Nonempty AuxCoordinate := ⟨(0, ⟨0, fun _ => 0⟩)⟩
    unfold N
    positivity
  refine ⟨N * (B * C), by positivity, ?_⟩
  intro c y a R hStationary hSmall U
  obtain ⟨p, hp, _, hNorm⟩ := hRecover hStationary hSmall
  let q := assembleAux (rotateSmallSlots U p)
  have hRealize : realizeAux q = rotatedAux U a := by
    change realizeAux (assembleAux (rotateSmallSlots U p)) = rotatedAux U a
    rw [realizeAux_rotateSmallSlots, hp]
  have hSmooth : ∀ f ∈ auxFields (realizeAux q), ∀ n : ℕ, ContDiff ℝ n f := by
    rw [hRealize]
    intro f hf n
    exact rotation_smooth U (fun g hg => (hStationary.regular g hg).1 n) f hf
  have hQ : ‖q‖ ≤ B * ‖p‖ :=
    rotateSmallSlots_norm_bound U (le_trans zero_le_one (le_max_left 1 D))
      ((hRotate U).trans (le_max_right 1 D)) p
  rw [← hRealize]
  apply smallAux_realizeAux hSmooth
  change N * ‖q‖ < (N * (B * C)) * R
  calc
    _ ≤ N * (B * ‖p‖) := mul_le_mul_of_nonneg_left hQ hN.le
    _ ≤ N * (B * (C * auxNorm a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm hB.le) hN.le
    _ = (N * (B * C)) * auxNorm a := by ring
    _ < _ := mul_lt_mul_of_pos_left hSmall.2 (by positivity)

end QG.Scalar.Measurements.Stations
