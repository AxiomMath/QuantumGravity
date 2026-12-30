import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier

/-! Finite-band dependence of the laboratory reading on the strong phase. -/

noncomputable section

open Filter MeasureTheory Metric

namespace QG.Scalar.Fields

open ScalarModel Geometry.Dirichlet Scattering QG.Scalar.Laboratory
open private realMultiplier_physical pair_weight_move from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- For a laboratory weight supported in a ball of radius `M`, every
spectral radius above `L * M` retains the exact reading. One threshold works
for all strong phase points, with the physical pairing on momentum Lebesgue measure. -/
theorem high_phase_reading_cut {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    (hSupp : ∃ M : ℝ, ∀ k, w k ≠ 0 → ‖k‖ ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ↥freeSpace,
      newtonStrongReading hL hr hκ hw hW (newtonCut N z) =
        newtonStrongReading hL hr hκ hw hW z := by
  obtain ⟨M, hM⟩ := hSupp
  have hLarge : ∀ᶠ N : ℕ in atTop, L * M < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (L * M)
  filter_upwards [hLarge] with N hN z
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z), newtonCut_apply]
  simp only [newtonStrongReading, newtonEnergyMultiplier, realMultiplier_physical,
    trialWeakPhasePair_physical, pair_weight_move, window_weight_pair]
  apply congrArg (fun v : ℝ => (2 : ℝ)⁻¹ * (2 * v))
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  by_cases hk : w (L⁻¹ • k) = 0
  · simp only [newtonEnergyReadingSymbol, newtonPulledWeight, hk, zero_div, mul_zero, zero_mul]
  · have hNorm := hM _ hk
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le] at hNorm
    have hBall : k ∈ ball (0 : Space3) (N : ℝ) :=
      mem_ball_zero_iff.mpr (((inv_mul_le_iff₀ hL).mp hNorm).trans_lt hN)
    simp only [ScalarModel.sq, energyCutoff, Set.indicator_of_mem hBall]

end QG.Scalar.Fields
