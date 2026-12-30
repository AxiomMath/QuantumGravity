import QG.Scalar.Laboratory.Newton.Densities.NewtonWaveVolume
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

/-! The actual screen and output taper preserve the center-volume
estimate for the windowed incident wave. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private memLp_two_iff from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private lintegral_sq_toLp from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterVolume
open private center_wave_sq_measurable from QG.Scalar.Laboratory.Newton.Densities.NewtonWaveVolume

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- A measurable scalar dominated by the weak localized amplitude has
an L² cost equal to the incident norm times the position bump's scale
to the power three halves. -/
theorem newton_localized_volume : ∃ C > (0 : ℝ), ∀ {ℓ B : ℝ}, 1 ≤ ℓ → 0 ≤ B →
    ∀ {θ θ' : Space3 → ℝ} (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
      (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1)
      (x : ↥freeSpace) (Y : Space3 → ↥freeSpace),
      (∀ b, weakHilbert (Y b) = hilbertFreeSpace.starProjection
        ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
          (trialEinsteinCenterMultiply (trialEinsteinPositionBump trialPositionBump ℓ b)
            (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x))))) →
      ∀ d : Space3 → ℝ, Measurable d → (∀ b, |d b| ≤ B * weakNorm (Y b)) →
        ∃ hd : MemLp d 2 volume, ‖hd.toLp d‖ ≤ C * B * weakNorm x * (ℓ * Real.sqrt ℓ) := by
  obtain ⟨C, hC, waveVolume⟩ := newton_wave_volume
  refine ⟨C, hC, ?_⟩
  intro ℓ B hℓ hB θ θ' hθ hθ₁ hθ' hθ'₁ x Y hFactor d hdMeas hD
  let U := trialEinsteinTaperedPosition hθ hθ₁
  let T := trialEinsteinTaperedPosition hθ' hθ'₁
  let p := U (weakHilbert x)
  let w := fun b => trialEinsteinCenterMultiply (trialEinsteinPositionBump trialPositionBump ℓ b) p
  let S := ℓ * Real.sqrt ℓ
  let P := C * B * weakNorm x * S
  have hS : 0 ≤ S := mul_nonneg (zero_le_one.trans hℓ) (Real.sqrt_nonneg _)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (mul_nonneg hC.le hB) (norm_nonneg _)) hS
  have hInput : ‖p‖ ≤ weakNorm x :=
    (U.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (trialEinsteinTaperedPosition_norm hθ hθ₁)
        (norm_nonneg _)).trans_eq (one_mul _))
  have hT : ‖T.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact trialEinsteinTaperedPosition_norm hθ' hθ'₁
  have hOutput (b : Space3) : weakNorm (Y b) ≤ ‖w b‖ := by
    unfold weakNorm
    rw [hFactor]
    exact (hilbertFreeSpace.norm_starProjection_apply_le _).trans
      ((T.adjoint.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _)))
  have hwMeas : Measurable (fun b => ‖w b‖ₑ ^ (2 : ℕ)) := center_wave_sq_measurable ℓ p
  have hL2 : (∫⁻ b, ‖d b‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal P ^ (2 : ℕ) := by
    calc
      _ ≤ ∫⁻ b, ENNReal.ofReal B ^ (2 : ℕ) * ‖w b‖ₑ ^ (2 : ℕ) := by
        apply lintegral_mono
        intro b
        change ‖d b‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal B ^ (2 : ℕ) * ‖w b‖ₑ ^ (2 : ℕ)
        rw [← mul_pow, ← ofReal_norm (w b), ← ENNReal.ofReal_mul hB, ← ofReal_norm (d b)]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by
          rw [Real.norm_eq_abs]
          exact (hD b).trans (mul_le_mul_of_nonneg_left (hOutput b) hB))) 2
      _ = ENNReal.ofReal B ^ (2 : ℕ) * (∫⁻ b, ‖w b‖ₑ ^ (2 : ℕ)) :=
        lintegral_const_mul _ hwMeas
      _ ≤ ENNReal.ofReal B ^ (2 : ℕ) *
          (ENNReal.ofReal (C * S) * ‖p‖ₑ) ^ (2 : ℕ) :=
        mul_le_mul_right (waveVolume hℓ p) _
      _ ≤ _ := by
        rw [← mul_pow]
        apply pow_le_pow_left' _ 2
        rw [← ofReal_norm p, ← ENNReal.ofReal_mul (mul_nonneg hC.le hS),
          ← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hInput (mul_nonneg hC.le hS)) hB).trans_eq (by unfold P; ring))
  have hd : MemLp d 2 volume :=
    (memLp_two_iff hdMeas.aestronglyMeasurable).mpr
      (hL2.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  refine ⟨hd, ?_⟩
  rw [lintegral_sq_toLp hd, ← ofReal_norm (hd.toLp d), ← ENNReal.ofReal_pow (norm_nonneg _) 2,
    ← ENNReal.ofReal_pow hP 2, ENNReal.ofReal_le_ofReal_iff (sq_nonneg P)] at hL2
  exact (sq_le_sq₀ (norm_nonneg _) hP).mp hL2

end QG.Scalar.Laboratory
