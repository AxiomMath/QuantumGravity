import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineCutoffComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowerCaps

/-! The sharp order-44 continuation caps supply the coarser comparison
chart at the original order-ten spatial rescaling. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem eventually_carrierAffineReachedCutoffAt_of_highCaps {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B γ β : ℝ} (hγ₁ : γ ≤ 1/2000) (hβ₁ : β < 1/100) :
    ∀ᶠ S : ℝ in atTop, ∀ (Q : ℝ) (n : ℕ)
      (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ),
      let μ := weakScale S
      let ε := S^(-γ)
      let time := cylinderUndividedTimeTail P M 2 (configurationSources 2 n a (u t))
      HasDerivAt u (cylinderCompressedField P M 2 n Q a (u t)) t →
      (u t).FourierReal → (u t).MetricSymmetric →
      (∀ b, cylinderCut n (u t b) = u t b) →
      (∑ b, ∑ k, ‖time b k‖) ≤ 1/2 →
      Real.sqrt (carrierSymmetricEnergySq ε 22 n time (fun k => u t (.inr k))) ≤ S^β*μ →
      B*μ^2 + carrierReachedConfigurationHigh ε 22 n (u t) ≤ S^β*μ^2 →
      CarrierReachedCutoffAt P M S Q n B a u t := by
  let C := Real.sqrt ((3/2 : ℝ)*(Fintype.card ReducedComponent : ℝ)*Fintype.card Index)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hβ₁)).eventually_ge_atTop (2*C)] with S hS hScale
  intro Q n a u t μ ε time hFlow hReal hSym hCut hRows hE hH
  let e := S^(-1/2000 : ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg (zero_le_one.trans hS) _
  have heε : e ≤ ε := Real.rpow_le_rpow_of_exponent_le hS (by linarith only [hγ₁])
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hγScale : (2*C)*S^β ≤ S^(1/100 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg (zero_le_one.trans hS) β)
    rwa [← Real.rpow_add (zero_lt_one.trans_le hS), sub_add_cancel] at h
  have hRate (k : ReducedRate) : carrierRescaledNorm e 5
      (fun l ξ => cylinderCut n (u t (.inr k)) (l,ξ)) ≤ ENNReal.ofReal (2*(S^β*μ)) :=
    (carrierRescaledNorm_scale_order_le he heε (by decide : 5 ≤ 22) _).trans
      ((enorm_carrierSymmetricEnergySq_controls_rate ε 22 n time
        (fun k => u t (.inr k)) hRows k).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (by norm_num))))
  have hLoE := sqrt_carrierSymmetricEnergySq_le_of_rate e 5 n time (fun k => u t (.inr k))
    hRows (show 0 ≤ 2*(S^β*μ) by positivity) hRate
  have hLoH : carrierReachedConfigurationHigh e 5 n (u t) ≤
      carrierReachedConfigurationHigh ε 22 n (u t) := by
    unfold carrierReachedConfigurationHigh
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [ofReal_norm,enorm_cylinderCutRescaledWeight_eq_projected]
    exact (carrierRescaledNorm_scale_order_le he heε (by decide : 5 ≤ 22) _).trans
      (carrierReachedConfigurationHigh_bounds ε 22 n (u t) j)
  refine ⟨hFlow,hReal,hSym,hCut,hRows,hLoE.trans ?_,
    (add_le_add_right hLoH _).trans (hH.trans ?_)⟩
  · change C * (2*(S^β*μ)) ≤ S^(1/100 : ℝ)*μ
    rw [show C*(2*(S^β*μ)) = ((2*C)*S^β)*μ by ring]
    exact mul_le_mul_of_nonneg_right hγScale hμ
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS hβ₁.le) (sq_nonneg μ)

end QG.Scalar.Geometry.AuxiliaryPrice
