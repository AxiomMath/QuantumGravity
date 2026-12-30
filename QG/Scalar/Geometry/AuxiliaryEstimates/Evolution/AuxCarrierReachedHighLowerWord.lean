import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeWord
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCommutedTimeEstimate

/-! Padding derivative words compares even-order Sobolev prices with
the order-43 time-rate maximum. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderEnvelopeDifferentiated_eq_selected from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz

theorem eLpNorm_cylinderRescaledMode_twentyOne_le_timeWordMax (ε : ℝ) (n : ℕ)
    (v : Index → CylinderL2) (a : Index) :
    eLpNorm (cylinderRescaledMode ε 21 (fun l ξ => cylinderCut n (v a) (l,ξ))) 2 phaseFrequencyMeasure ≤
      (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞) *
        ENNReal.ofReal (cylinderRescaledCutJetMax ε n 43 v) := by
  let C : ℝ≥0∞ := Fintype.card (Fin 42 → Option Index)
  let M := ENNReal.ofReal (cylinderRescaledCutJetMax ε n 43 v)
  let W := eLpNorm (cylinderRescaledMode ε 21 (fun l ξ => cylinderCut n (v a) (l,ξ))) 2 phaseFrequencyMeasure
  change W ≤ C * M
  have hC : 1 ≤ C := by
    change (1 : ℝ≥0∞) ≤ (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := Fin 42 → Option Index)))
  have hWord (I : Fin 42 → Option Index) : ‖cylinderRescaledCutJet ε I n (v a)‖ₑ ≤ M := by
    rw [← cylinderRescaledCutJet_snoc_none ε I n (v a), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_cylinderRescaledCutJet_le_max ε n 43 v _ a)
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow]
  dsimp only [W]
  rw [← sum_enorm_sq_cylinderRescaledCutJet]
  calc
    _ ≤ ∑ _ : Fin 42 → Option Index, M^2 := Finset.sum_le_sum (fun I _ => pow_le_pow_left' (hWord I) 2)
    _ = C * M^2 := by simp only [C,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ C^2 * M^2 := mul_le_mul' (show C ≤ C^2 by
      simpa only [pow_two,mul_one] using (mul_le_mul_right hC C)) le_rfl

end QG.Scalar.Geometry.AuxiliaryPrice
