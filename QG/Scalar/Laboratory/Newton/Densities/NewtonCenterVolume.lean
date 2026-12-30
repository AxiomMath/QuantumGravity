import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionVolume
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinBumpBounds

/-! The center integral of the actual position bump has the same cost
as its spatial integral. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Scattering
open private eLpNorm_two_pow from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

set_option autoImplicit false

private theorem lintegral_sq_toLp {F : Type*} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : MemLp f 2 volume) :
    (∫⁻ a, ‖f a‖ₑ ^ (2 : ℕ)) = ‖hf.toLp f‖ₑ ^ (2 : ℕ) := by
  rw [Lp.enorm_toLp, eLpNorm_two_pow hf.aestronglyMeasurable]

/-- The radial profile is even, so the center and spatial differences
give the same squared bump integral. -/
theorem newton_center_volume : ∃ C > (0 : ℝ), ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ a : Space3,
    (∫⁻ b, ‖trialEinsteinPositionBump trialPositionBump ℓ b a‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (C * (ℓ * Real.sqrt ℓ)) ^ (2 : ℕ) := by
  obtain ⟨C, hC, hVolume⟩ := newton_position_bump_volume
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ a
  let f := fun b : Space3 => trialPositionBump (ℓ⁻¹ • (b-a))
  obtain ⟨_, _, hf, hBound⟩ := hVolume hℓ a
  have hDiff (b : Space3) : trialEinsteinPositionBump trialPositionBump ℓ b a = f b := by
    rw [trialEinsteinPositionBump, show a - b = -(b - a) by abel, smul_neg]
    simp only [f, trialPositionBump, norm_neg]
  simp_rw [hDiff]
  rw [lintegral_sq_toLp hf, ← ofReal_norm]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hBound) 2

end QG.Scalar.Laboratory
