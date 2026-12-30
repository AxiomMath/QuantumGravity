import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierStrictEnergyBudget

/-! The signed coupled energy estimate for configuration and rates.
The Duhamel configuration bound is used in its integral form. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The normalized rate energy and configuration price satisfy one signed
Volterra estimate. The integral formulation admits the configuration norm
obtained from Duhamel without requiring that norm to be differentiable. -/
theorem carrier_coupled_signed_energy_bound_frozen {μ Q C CE CH T : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH)
    (E H : ℝ → ℝ) (hcE : ContinuousOn E (Ioo (-T) T)) (hcH : ContinuousOn H (Ioo (-T) T))
    (hpos : ∀ s ∈ Ioo (-T) T, 0 ≤ E s ∧ 0 ≤ H s)
    (hE : ∀ s ∈ Ioo (-T) T, E s ≤ CE * μ + C * ∫ r in Ι 0 s, ((1 + Q * μ ^ 2) * E r + Q * μ * H r))
    (hH : ∀ s ∈ Ioo (-T) T, H s ≤ CH * μ ^ 2 + C * μ * ∫ r in Ι 0 s, (E r + H r))
    {t : ℝ} (ht : |t| < T) :
    E t / μ + H t / μ ^ 2 ≤ (CE + CH) * Real.exp (C * (2 + Q * μ ^ 2) * |t|) := by
  let U (s : ℝ) := E s / μ + H s / μ ^ 2
  have hμ₂ := sq_pos_of_pos hμ
  have hQ₂ : 0 ≤ Q * μ ^ 2 := by positivity
  have hT : 0 < T := (abs_nonneg t).trans_lt ht
  have hU (s : ℝ) (hs : s ∈ Ioo (-T) T) : 0 ≤ U s :=
    add_nonneg (div_nonneg (hpos s hs).1 hμ.le) (div_nonneg (hpos s hs).2 hμ₂.le)
  change U t ≤ _
  apply QG.Scalar.Geometry.Dirichlet.volterra_bound_signed (add_nonneg hCE hCH)
    (mul_nonneg hC (by positivity)) hU ((hcE.div_const μ).add (hcH.div_const (μ ^ 2))) _ ht
  intro s hs
  have hIcc : uIcc 0 s ⊆ Ioo (-T) T :=
    ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hT, hT⟩ hs
  have hIoc : Ι 0 s ⊆ Ioo (-T) T := uIoc_subset_uIcc.trans hIcc
  have hEi := intervalIntegrable_iff.mp ((hcE.mono hIcc).intervalIntegrable (μ := volume))
  have hHi := intervalIntegrable_iff.mp ((hcH.mono hIcc).intervalIntegrable (μ := volume))
  let X := (∫ r in Ι 0 s, E r) / μ
  let Y := (∫ r in Ι 0 s, H r) / μ ^ 2
  have hX : 0 ≤ X := div_nonneg (setIntegral_nonneg measurableSet_uIoc fun r hr =>
    (hpos r (hIoc hr)).1) hμ.le
  have hY : 0 ≤ Y := div_nonneg (setIntegral_nonneg measurableSet_uIoc fun r hr =>
    (hpos r (hIoc hr)).2) hμ₂.le
  have hsum : |∫ r in 0..s, U r| = X + Y := by
    rw [intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg
      (setIntegral_nonneg measurableSet_uIoc fun r hr => hU r (hIoc hr))]
    unfold U X Y
    rw [integral_add (hEi.div_const _) (hHi.div_const _), integral_div, integral_div]
  have hE' : E s / μ ≤ CE + C * ((1 + Q * μ ^ 2) * X + (Q * μ ^ 2) * Y) := by
    refine (div_le_div_of_nonneg_right (hE s hs) hμ.le).trans_eq ?_
    rw [integral_add (hEi.const_mul (1 + Q * μ ^ 2)) (hHi.const_mul (Q * μ)),
      integral_const_mul, integral_const_mul]
    dsimp only [X, Y]
    field_simp
  have hH' : H s / μ ^ 2 ≤ CH + C * (X + μ * Y) := by
    refine (div_le_div_of_nonneg_right (hH s hs) hμ₂.le).trans_eq ?_
    rw [integral_add hEi hHi]
    dsimp only [X, Y]
    field_simp
  have hμY := mul_le_of_le_one_left hY hμ₁
  rw [hsum]
  unfold U
  nlinarith only [hE', hH', mul_le_mul_of_nonneg_left hμY hC, mul_nonneg hC hY]

theorem eventually_carrierSignedEnergy_strict_bootstrap_frozen {C CE CH T b : ℝ}
    (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH) (hT : 0 ≤ T) (hb : 0 < b) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, 0 ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      let μ := weakScale S
      ∀ {r : ℝ}, r ≤ T →
      ∀ (E H : ℝ → ℝ), ContinuousOn E (Ioo (-r) r) → ContinuousOn H (Ioo (-r) r) →
      (∀ t ∈ Ioo (-r) r, 0 ≤ E t ∧ 0 ≤ H t) →
      (∀ t ∈ Ioo (-r) r, E t ≤ CE * μ + C * ∫ r in Ι 0 t, ((1 + Q * μ ^ 2) * E r + Q * μ * H r)) →
      (∀ t ∈ Ioo (-r) r, H t ≤ CH * μ ^ 2 + C * μ * ∫ r in Ι 0 t, (E r + H r)) →
      ∀ t ∈ Ioo (-r) r, E t < S ^ b * μ ∧ H t < S ^ b * μ ^ 2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    eventually_carrierGronwall_strict_bootstrap (add_nonneg hCE hCH)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hT hb] with S hS hμ₁ hStrict
  intro Q hQ hQmax μ r hr E H hcE hcH hpos hE hH t ht
  have hμ : 0 < μ := by
    unfold μ weakScale
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hS) _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have ht' : |t| < r := abs_lt.mpr ht
  have hBudget := carrier_coupled_signed_energy_bound_frozen hμ hμ₁.le hQ hC hCE hCH E H hcE hcH hpos hE hH ht'
  refine hStrict Q hQ hQmax t (E t) (H t) (ht'.le.trans hr) (hpos t ht).1 (hpos t ht).2 ?_
  refine hBudget.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (add_nonneg hCE hCH))
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
  have hq : 0 ≤ Q * μ ^ 2 := by positivity
  nlinarith only [mul_nonneg hC hq]

end QG.Scalar.Geometry.AuxiliaryPrice
