import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPlaneTaylor
import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorColumnSymmetry

/-! The position patch and outgoing band for the polarized calibration cubic. -/

noncomputable section
open MeasureTheory Set Metric

namespace QG.Scalar.Scattering
open ScalarModel ContinuousMultilinearMap

namespace FittedTaylorWickSymmetry

/-- A scalar on the multilinear form multiplies each evaluated tail entry. -/
theorem tailKernel_I {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hS : HasCompactSupport θ') {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)
    (c : Constants) (a : Spins (Fintype.card (TrialNegativeSlots ε)))
    (b : Spins (Fintype.card (TrialPositiveSlots ε)))
    (k : Shell (Fintype.card (TrialNegativeSlots ε)))
    (l : Shell (Fintype.card (TrialPositiveSlots ε))) :
    tailKernel hg hθm hθ'm hθ hθ' hS ε (Complex.I • A) c a b k l =
      Complex.I * tailKernel hg hθm hθ'm hθ hθ' hS ε A c a b k l := by
  simp only [tailKernel, trialLocalizedTaylorCoeff, smul_apply, smul_eq_mul]

end FittedTaylorWickSymmetry

namespace ParticleCalibration
open FittedGramSymmetry FittedTaylorWickSymmetry

def patch (L : ℝ) (p : Space3) : ℝ := trialPositionBump (L⁻¹ • p)

theorem patch_measurable (L : ℝ) : Measurable (patch L) :=
  (trialPositionBump_contDiff 0).continuous.measurable.comp (measurable_const_smul L⁻¹)

theorem patch_integrable {L : ℝ} (hL : 0 < L) : Integrable (patch L) :=
  trialPositionBump_scaled_integrable L hL

theorem patch_radial (L : ℝ) : Radial (patch L) := by
  intro Q k
  simp only [patch, trialPositionBump, norm_smul, Q.norm_map]

def bandMask (j : ℕ) : Space3 → ℝ := (unitBand j).indicator (fun _ => 1)

theorem bandMask_measurable (j : ℕ) : Measurable (bandMask j) :=
  measurable_const.indicator (unitBand_measurable j)

theorem bandMask_bounds (j : ℕ) (k : Space3) : bandMask j k ∈ Icc 0 1 := by
  by_cases hk : k ∈ unitBand j
  · rw [bandMask, indicator_of_mem hk]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [bandMask, indicator_of_notMem hk]
    exact ⟨le_rfl, zero_le_one⟩

private theorem bandMask_support (j : ℕ) :
    Function.support (bandMask j) ⊆ closedBall (0 : Space3) (width j) := by
  intro k hk
  have hb : k ∈ unitBand j := by
    by_contra hn
    exact (Function.mem_support.mp hk) (indicator_of_notMem hn _)
  exact mem_closedBall_zero_iff.mpr hb.2.le

theorem bandMask_compact (j : ℕ) : HasCompactSupport (bandMask j) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (bandMask_support j)

theorem bandMask_radial (j : ℕ) : Radial (bandMask j) := by
  intro Q k
  by_cases hk : k ∈ unitBand j
  · rw [bandMask, indicator_of_mem ((unitBand_invariant j Q k).2 hk), indicator_of_mem hk]
  · rw [bandMask, indicator_of_notMem (fun h => hk ((unitBand_invariant j Q k).1 h)),
      indicator_of_notMem hk]

theorem PlaneMask.term_tailLaws (P : PlaneMask) (c : Constants) (L : ℝ) (j : ℕ) :
    ∀ e ∈ (P.term c).polarization,
      TailLaws (patch_measurable L) (measurable_const (a := (1 : ℝ))) (bandMask_measurable j)
        (fun _ => ⟨zero_le_one, le_rfl⟩) (bandMask_bounds j) (bandMask_compact j)
        e.1 (Complex.I • e.2) c := by
  intro e he
  apply tailLaws_of_formLaws (hA := P.term_formLaws c (width j) e he)
  · exact bandMask_support j
  · exact patch_radial L
  · intro _ _; rfl
  · exact bandMask_radial j

end ParticleCalibration
end QG.Scalar.Scattering
