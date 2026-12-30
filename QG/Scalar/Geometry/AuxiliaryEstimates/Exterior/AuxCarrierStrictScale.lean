import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierGronwallGrowth

/-! The large-scale strict improvement supplied by a normalized
carrier Gronwall bound on either sign of the time interval. -/

noncomputable section
open Filter QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The scale threshold is uniform in the carrier, time, and any
nonnegative cutoff energy and configuration satisfying the same
normalized Gronwall bound. -/
theorem eventually_carrierGronwall_strict_bootstrap {C K T b : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 ≤ T) (hb : 0 < b) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, 0 ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ t E H : ℝ, |t| ≤ T → 0 ≤ E → 0 ≤ H →
        E / weakScale S + H / weakScale S ^ 2 ≤
          C * Real.exp (K * (1 + Q * weakScale S ^ 2) * |t|) →
        E < S ^ b * weakScale S ∧ H < S ^ b * weakScale S ^ 2 := by
  have hHalf : 0 < b / 2 := by positivity
  have hGrow := (tendsto_rpow_atTop hHalf).eventually_gt_atTop C
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_exp_carrierGronwall_le_rpow (mul_nonneg hK hT) hHalf,hGrow]
    with S hS hExp hC'
  intro Q hQ hQS t E H ht hE hH hBudget
  have hSpos : 0 < S := zero_lt_one.trans hS
  have hμ : 0 < weakScale S := by
    unfold weakScale
    exact mul_pos (Real.rpow_pos_of_pos hSpos _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hP : 0 < S ^ (b / 2) := Real.rpow_pos_of_pos hSpos _
  have hExp' : Real.exp (K * (1 + Q * weakScale S ^ 2) * |t|) ≤ S ^ (b / 2) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (hExp Q hQS)
    rw [show K * T * (1 + Q * weakScale S ^ 2) = K * (1 + Q * weakScale S ^ 2) * T by ring]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hNorm : E / weakScale S + H / weakScale S ^ 2 < S ^ b := by
    calc
      _ ≤ C * Real.exp (K * (1 + Q * weakScale S ^ 2) * |t|) := hBudget
      _ ≤ C * S ^ (b / 2) := mul_le_mul_of_nonneg_left hExp' hC
      _ < S ^ (b / 2) * S ^ (b / 2) := mul_lt_mul_of_pos_right hC' hP
      _ = S ^ b := by rw [← Real.rpow_add hSpos, add_halves]
  constructor
  · apply (div_lt_iff₀ hμ).mp
    exact (le_add_of_nonneg_right (div_nonneg hH (sq_nonneg _))).trans_lt hNorm
  · apply (div_lt_iff₀ (sq_pos_of_pos hμ)).mp
    exact (le_add_of_nonneg_left (div_nonneg hE hμ.le)).trans_lt hNorm

end QG.Scalar.Geometry.AuxiliaryPrice
