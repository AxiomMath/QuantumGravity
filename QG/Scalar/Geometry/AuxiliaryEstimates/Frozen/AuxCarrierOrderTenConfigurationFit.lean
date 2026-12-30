import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSourceFit
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice

/-! The low harmonic Taylor chart fits the manuscript's tenth-order
configuration envelope. The Fourier derivative estimates use their own
rescaled norms. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm_order_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice

/-- For source order at most three, the actual reached configuration
lies in any prescribed small Taylor chart, uniformly over the cutoff.
Only the fixed tenth-order configuration envelope is used. -/
theorem eventually_carrierConfigurationSources_orderTen_fits {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : s ≤ 3)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      (∀ j, ‖a j‖ ≤ C * weakScale S) →
      (∀ j, eLpNorm (cylinderRescaledMode (S ^ (-1/2000 : ℝ)) 5 (fun l k => u (.inl j) (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (C * (S ^ (1/100 : ℝ) * weakScale S ^ 2))) →
      let A := configurationSources s n a u
      ‖A‖ < δ ∧ P.Fits s A ∧ M.Fits s A ∧ ‖cylinderMassSource M s A‖ < 1/2 ∧
        ∀ j, modeSourceNorm 0 1 (sourceDensity s (A j)) ≤ ENNReal.ofReal δ := by
  have hd : (1/2000 : ℝ) * ((2*(s+2) : ℕ) : ℝ) + 1/100 < 1/2 := by
    have hn : 2*(s+2) ≤ 10 := by omega
    have hr : ((2*(s+2) : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hn
    linarith
  filter_upwards [eventually_carrierConfigurationSources_bootstrap_fits P M s
    (by norm_num : 0 ≤ (1/2000 : ℝ)) hC hδ hd, eventually_ge_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one] with S hFit hS hμ
  intro n a u ha hu
  apply hFit n a u ha
  intro j
  have hμ₀ : 0 ≤ weakScale S := weakScale_nonneg hS
  have hμ₂ : weakScale S ^ 2 ≤ weakScale S := by
    rw [pow_two]
    exact mul_le_of_le_one_left hμ₀ hμ.le
  rw [show (-(1/2000 : ℝ)) = (-1/2000 : ℝ) by ring]
  refine ((carrierRescaledNorm_order_mono (S ^ (-1/2000 : ℝ))
    (show s+2 ≤ 5 by omega) (u (.inl j))).trans (hu j)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ₂ (Real.rpow_nonneg (by linarith) _)) hC

end QG.Scalar.Geometry.AuxiliaryPrice
