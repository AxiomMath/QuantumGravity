import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanScale
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierGronwallGrowth

/-! Parameter choices for the fixed-coefficient coupled budget on the
manuscript carrier range. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

theorem eventually_carrierUniformOrderTen_scale {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop,
      let ε := S ^ (-1/2000 : ℝ)
      let μ := weakScale S
      let L := (1 + D) * S ^ (3/200 : ℝ)
      1 < S ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < μ ∧ 1 ≤ L ∧
        D * (ε ^ (10 : ℕ))⁻¹ * S ^ (1/100 : ℝ) ≤ L ∧
        (1 + 6 * Real.pi) * L ^ 2 * μ ≤ 1 ∧ L * μ ^ 2 < δ := by
  have hlim := (tendsto_weakScale_power (b := 3/100) (by norm_num)).const_mul
    ((1 + 6 * Real.pi) * (1 + D) ^ 2)
  simp only [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_carrierPhysicalMean_orderTen_scale hD hδ,
    hlim.eventually_lt_const zero_lt_one] with S hS hOld hScale
  dsimp only at hOld ⊢
  obtain ⟨hε,hε₁,_,hL,hPrice,_,hSmall⟩ := hOld
  refine ⟨hS,hε,hε₁,?_ ,hL,hPrice,?_,hSmall⟩
  · unfold weakScale
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hS) _)
      (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  · rw [mul_pow, ← Real.rpow_natCast (S ^ (3 / 200 : ℝ)) 2, ← Real.rpow_mul (zero_le_one.trans hS.le),
      show (3/200 : ℝ) * ↑(2 : ℕ) = 3/100 by norm_num, ← mul_assoc, mul_assoc
        ((1 + 6 * Real.pi) * (1 + D) ^ 2)]
    exact hScale.le

end QG.Scalar.Geometry.AuxiliaryPrice
