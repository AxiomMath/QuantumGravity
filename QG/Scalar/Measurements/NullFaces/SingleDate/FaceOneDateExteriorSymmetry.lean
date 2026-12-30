import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrderedAppend
import QG.Scalar.Laboratory.Dials.DialOrderedPermutations

/-! The sharp position mask commutes with the simultaneous bosonic average. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingOccupationLocalization
  (PositionSector exterior exterior_ae_eq)
open QG.Canonical.ReserveFibre (symmetrization)
open private dialAmbientPerm dialAmbientPerm_rep dialSpinPerm dialSpinPerm_apply
  from QG.Scalar.Laboratory.Dials.DialOrderedPermutations
open private sectorRep from QG.Boson.Completion
open private ambient_eq sectorRep_sum sectorRep_smul
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

private theorem oneDateExterior_rep (r : ℝ) {n : ℕ} (u : PositionSector n) :
    sectorRep (exterior r n u) =ᵐ[volume]
      {k : Shell n | ∃ j, r ≤ ‖k j‖}.indicator (sectorRep u) := by
  filter_upwards [exterior_ae_eq r n u] with k hk
  funext σ
  change (exterior r n u k) σ = _
  change (exterior r n u k) = _ at hk
  rw [hk]
  by_cases h : k ∈ {k : Shell n | ∃ j, r ≤ ‖k j‖} <;> simp [h, sectorRep]

private theorem oneDateExterior_perm {n : ℕ} (r : ℝ) (u : PositionSector n)
    (π : Equiv.Perm (Fin n)) :
    exterior r n (dialAmbientPerm π u) = dialAmbientPerm π (exterior r n u) := by
  apply ambient_eq
  let E := {k : Shell n | ∃ j, r ≤ ‖k j‖}
  filter_upwards [oneDateExterior_rep r (dialAmbientPerm π u), dialAmbientPerm_rep π u,
    dialAmbientPerm_rep π (exterior r n u),
    (shell_perm_preserving π).quasiMeasurePreserving.ae (oneDateExterior_rep r u)]
    with k hCut hPerm hOther hPull
  change sectorRep (exterior r n (dialAmbientPerm π u)) k = E.indicator _ k at hCut
  change sectorRep (exterior r n u) (k ∘ π) = E.indicator _ (k ∘ π) at hPull
  have hEq : k ∘ π ∈ E ↔ k ∈ E := by
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨π j,hj⟩
    · rintro ⟨j,hj⟩
      obtain ⟨l,rfl⟩ := π.surjective j
      exact ⟨l,hj⟩
  rw [hCut, hOther]
  funext σ
  rw [hPull]
  by_cases h : k ∈ E
  · rw [indicator_of_mem h, indicator_of_mem (hEq.mpr h), hPerm]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun hp => h (hEq.mp hp))]
    rfl

private theorem dialAmbientPerm_norm_le {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : PositionSector n) : ‖dialAmbientPerm π u‖ ≤ ‖u‖ := by
  let U : PositionSector n →ₗᵢ[ℂ] PositionSector n :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (shell_perm_preserving π)
  let e := Equiv.piCongrLeft (fun _ : Fin n => Component) π
  have hSpin : ‖dialSpinPerm π‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).norm_map v).le
  change ‖(dialSpinPerm π).compLpL 2 volume (U u)‖ ≤ ‖u‖
  calc
    _ ≤ ‖(dialSpinPerm π).compLpL 2 volume‖ * ‖U u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖u‖ := by
      rw [U.norm_map]
      exact mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_compLpL_le _).trans hSpin) (norm_nonneg _)
    _ = _ := one_mul _

/-- The normalized permutation average on the original position and spin labels. -/
def oneDatePositionSymmetrize (n : ℕ) : PositionSector n →L[ℂ] PositionSector n :=
  (↑n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n), dialAmbientPerm π

theorem oneDatePositionSymmetrize_rep {n : ℕ} (u : PositionSector n) :
    sectorRep (oneDatePositionSymmetrize n u) =ᵐ[volume] symmetrize (sectorRep u) := by
  let f (π : Equiv.Perm (Fin n)) := dialAmbientPerm π u
  have h := sectorRep_smul (↑n.factorial : ℂ)⁻¹ (∑ π, f π)
  have h' := sectorRep_sum Finset.univ f
  filter_upwards [h, h', ae_all_iff.mpr (fun π => dialAmbientPerm_rep π u)]
    with k hScale hSum hPerm
  simp only [oneDatePositionSymmetrize, smul_apply, sum_apply]
  rw [hScale]
  funext σ
  simp only [Pi.smul_apply, hSum, Finset.sum_apply, f, hPerm, symmetrize, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

theorem oneDatePositionSymmetrize_norm {n : ℕ} (u : PositionSector n) :
    ‖oneDatePositionSymmetrize n u‖ ≤ ‖u‖ := by
  have hN : (0 : ℝ) < ↑n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [oneDatePositionSymmetrize, smul_apply, sum_apply,
    norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (↑n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ‖dialAmbientPerm π u‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _ ≤ (↑n.factorial : ℝ)⁻¹ * ∑ _ : Equiv.Perm (Fin n), ‖u‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => dialAmbientPerm_norm_le π u)
        (inv_nonneg.mpr hN.le)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

theorem oneDatePositionSymmetrize_exterior {n : ℕ} (r : ℝ) (u : PositionSector n) :
    exterior r n (oneDatePositionSymmetrize n u) = oneDatePositionSymmetrize n (exterior r n u) := by
  simp only [oneDatePositionSymmetrize, smul_apply, sum_apply,
    map_smul, map_sum, oneDateExterior_perm]

/-- Whole configuration leakage of the normalized marked coefficient in
a single position chart, uniformly on coherent vectors of the filling sector. -/
theorem oneDateMarkedPosition_exterior {n : ℕ} (r : ℝ) (u : PositionSector n)
    (v : PositionSector 3) :
    ‖exterior r (n+3) ((symmetrization n 0 3 : ℂ) •
      oneDatePositionSymmetrize (n+3) (oneDateAppend u v))‖ ≤
    symmetrization n 0 3 *
      (‖exterior r n u‖ * ‖v‖ + ‖u‖ * ‖exterior r 3 v‖) := by
  have hS : 0 ≤ symmetrization n 0 3 := Real.sqrt_nonneg _
  rw [map_smul, oneDatePositionSymmetrize_exterior, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hS]
  exact mul_le_mul_of_nonneg_left ((oneDatePositionSymmetrize_norm _).trans
    (oneDateAppend_exterior r u v)) hS

end QG.Scalar.Laboratory
