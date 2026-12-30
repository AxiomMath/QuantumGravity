import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoupledSigned
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformOrderTenScale

/-! Strict signed energy improvement with the reopened entrance prices. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Subpower factors in the two homogeneous entrance prices leave the
signed Grönwall coefficient fixed. Each reopened trial cap improves to
half its value with one scale threshold. -/
theorem eventually_reopened_trial_caps_strict_of_signed_integrals
    {C CE CH T β : ℝ} (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH) (hT : 0 ≤ T)
    (hβ : β < 1/100) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, 0 ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      let μ := weakScale S
      let cap := S ^ (1/100 : ℝ)
      ∀ {r : ℝ}, r ≤ T →
      ∀ (E H : ℝ → ℝ), ContinuousOn E (Ioo (-r) r) → ContinuousOn H (Ioo (-r) r) →
      (∀ t ∈ Ioo (-r) r, 0 ≤ E t ∧ 0 ≤ H t) →
      (∀ t ∈ Ioo (-r) r,
        E t ≤ CE * S^β * μ + C * ∫ x in Ι 0 t, ((1 + Q*μ^2)*E x + Q*μ*H x)) →
      (∀ t ∈ Ioo (-r) r, H t ≤ CH * S^β * μ^2 + C * μ * ∫ x in Ι 0 t, (E x + H x)) →
      ∀ t ∈ Ioo (-r) r, E t < cap*μ/2 ∧ H t < cap*μ^2/2 := by
  let b := (1/100 - β) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hgap : 0 < (1/100 : ℝ) - (β+b) := by dsimp [b]; linarith
  have hGrowth := eventually_exp_carrierGronwall_le_rpow (mul_nonneg (by positivity : 0 ≤ 2*C) hT) hb
  have hPower := (tendsto_rpow_atTop hgap).eventually_gt_atTop (2*(CE+CH))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_le_const zero_lt_one, hGrowth,hPower] with
    S hS hμ₁ hGrowth hPower
  intro Q hQ hQmax μ cap r hr E H hcE hcH hpos hE hH t ht
  have hS₀ := zero_lt_one.trans hS
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hSβ := Real.rpow_nonneg hS₀.le β
  have hEBudget := carrier_coupled_signed_energy_bound_frozen hμ hμ₁ hQ hC
    (mul_nonneg hCE hSβ) (mul_nonneg hCH hSβ) E H hcE hcH hpos hE hH (abs_lt.mpr ht)
  have hexp : Real.exp (C*(2+Q*μ^2)*|t|) ≤ S^b := by
    refine (Real.exp_le_exp.mpr ?_).trans (hGrowth Q hQmax)
    have hq : 0 ≤ Q*μ^2 := by positivity
    calc
      _ ≤ (2*C)*(1+Q*μ^2)*|t| :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC hq]) (abs_nonneg _)
      _ ≤ (2*C)*(1+Q*μ^2)*T :=
        mul_le_mul_of_nonneg_left ((abs_lt.mpr ht).le.trans hr) (by positivity)
      _ = _ := by ring
  have hStrict : E t / μ + H t / μ^2 < cap/2 := by
    refine hEBudget.trans_lt ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_lt ?_)
    have hm := mul_lt_mul_of_pos_right hPower (Real.rpow_pos_of_pos hS₀ (β+b))
    rw [← Real.rpow_add hS₀] at hm
    have he : (1/100 : ℝ) - (β+b) + (β+b) = 1/100 := by ring
    rw [he] at hm
    have hh : (CE*S^β + CH*S^β)*S^b = (CE+CH)*S^(β+b) := by
      rw [Real.rpow_add hS₀]
      ring
    rw [hh]
    dsimp only [cap]
    linarith only [hm]
  have hEt := (le_add_of_nonneg_right (div_nonneg (hpos t ht).2 (sq_nonneg μ))).trans_lt hStrict
  have hHt := (le_add_of_nonneg_left (div_nonneg (hpos t ht).1 hμ.le)).trans_lt hStrict
  constructor
  · exact ((div_lt_iff₀ hμ).mp hEt).trans_eq (by ring)
  · exact ((div_lt_iff₀ (sq_pos_of_pos hμ)).mp hHt).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
