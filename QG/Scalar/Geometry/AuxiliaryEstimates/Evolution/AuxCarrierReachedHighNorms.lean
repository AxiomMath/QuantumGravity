import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTaylor

/-! Comparison of the exact continuous bootstrap quantities and the
ordinary weighted Fourier prices on the reached cutoff state. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private enorm_cylinderCutRescaledWeight rescaledCutWeight from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget

theorem enorm_cylinderCutRescaledWeight_eq_projected (ε : ℝ) (m n : ℕ) (v : CylinderL2) :
    ‖cylinderCutRescaledWeight ε m n v‖ₑ =
      carrierRescaledNorm ε m (fun l ξ => cylinderCut n v (l,ξ)) := by
  rw [enorm_cylinderCutRescaledWeight]
  refine eLpNorm_congr_ae ((cylinderCut_ae n v).mono fun p hp => ?_)
  change rescaledCutWeight ε m n p * v p =
    (((1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m : ℝ) : ℂ) * cylinderCut n v p
  by_cases h : p ∈ cylinderCutSet n <;> simp [rescaledCutWeight,hp,h]

theorem carrierReachedConfigurationHigh_bounds (ε : ℝ) (m n : ℕ) (u : CylinderReducedState)
    (j : ReducedComponent) :
    carrierRescaledNorm ε m (fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)) ≤
      ENNReal.ofReal (carrierReachedConfigurationHigh ε m n u) := by
  rw [← enorm_cylinderCutRescaledWeight_eq_projected, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (fun k : ReducedComponent => cylinderCutRescaledWeight ε m n (u (.inl k))) j)

/-- The high total configuration price is the sum of the entrance and
the attained increment prices. -/
theorem carrierReachedConfigurationHigh_bounds_source (ε : ℝ) (m s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (hProj : ∀ j, cylinderCut n (u (.inl j)) = u (.inl j)) {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (ha : ∀ j, carrierRescaledNorm ε m (sourceDensity s (a j)) ≤ ENNReal.ofReal H₀)
    (j : ReducedComponent) :
    carrierRescaledNorm ε m (sourceDensity s (configurationSources s n a u j)) ≤
      ENNReal.ofReal (H₀ + carrierReachedConfigurationHigh ε m n u) := by
  have hv := carrierReachedConfigurationHigh_bounds ε m n u j
  rw [hProj j] at hv
  exact (carrierRescaledNorm_configurationSources_le s n a u ε m j).trans
    ((add_le_add (ha j) hv).trans_eq (ENNReal.ofReal_add hH₀ (norm_nonneg _)).symm)

end QG.Scalar.Geometry.AuxiliaryPrice
