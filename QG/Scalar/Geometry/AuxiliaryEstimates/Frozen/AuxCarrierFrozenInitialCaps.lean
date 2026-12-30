import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-! The strict entrance caps needed by the signed bootstrap. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

theorem eventually_carrierReached_initial_caps_fortyFour {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ S : ℝ in atTop,
    let μ := weakScale S
    let cap := S^(1/100 : ℝ)
    ∀ (ε : ℝ) (n : ℕ) (u₀ : CylinderReducedState) (T₀ : Index → Index → CylinderL1),
      (∀ j : ReducedComponent, u₀ (.inl j) = 0) →
      (∑ b, ∑ k, ‖T₀ b k‖) ≤ 1/2 →
      (∀ k : ReducedRate, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (u₀ (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal (B*μ)) →
      Real.sqrt (carrierSymmetricEnergySq ε 22 n T₀ (fun k => u₀ (.inr k))) < cap*μ ∧
      B*μ^2+carrierReachedConfigurationHigh ε 22 n u₀ < cap*μ^2 := by
  let C := Real.sqrt ((3/2 : ℝ)*(Fintype.card ReducedComponent : ℝ)*Fintype.card Index)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).eventually_gt_atTop (max B (C*B))]
    with S hS hCap
  intro μ cap ε n u₀ T₀ hInit hMass hRate
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hS) _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hE := sqrt_carrierSymmetricEnergySq_le_of_rate ε 22 n T₀
    (fun k => u₀ (.inr k)) hMass (mul_nonneg hB hμ.le) hRate
  have hCut : carrierReachedConfigurationHigh ε 22 n u₀ = 0 := by
    unfold carrierReachedConfigurationHigh
    simp [hInit]
  constructor
  · refine hE.trans_lt ?_
    change C*(B*μ) < _
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right ((le_max_right B (C*B)).trans_lt hCap) hμ
  · rw [hCut,add_zero]
    exact mul_lt_mul_of_pos_right ((le_max_left B (C*B)).trans_lt hCap) (sq_pos_of_pos hμ)

end QG.Scalar.Geometry.AuxiliaryPrice
