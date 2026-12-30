import QG.Scalar.Geometry.Flow.ReadingVolterra

/-! The signed coupled energy estimate for configuration and rates.
The Duhamel configuration bound is used in its integral form. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The normalized rate energy and configuration price satisfy one signed
Volterra estimate. The integral formulation admits the configuration norm
obtained from Duhamel without requiring that norm to be differentiable. -/
theorem carrier_coupled_signed_energy_bound {μ Q C CE CH T : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH)
    (E H : ℝ → ℝ) (hcE : ContinuousOn E (Ioo (-T) T)) (hcH : ContinuousOn H (Ioo (-T) T))
    (hpos : ∀ s ∈ Ioo (-T) T, 0 ≤ E s ∧ 0 ≤ H s)
    (hE : ∀ s ∈ Ioo (-T) T, E s ≤ CE * μ + C * ∫ r in Ι 0 s, (E r + Q * μ * H r))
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
  have hE' : E s / μ ≤ CE + C * (X + (Q * μ ^ 2) * Y) := by
    refine (div_le_div_of_nonneg_right (hE s hs) hμ.le).trans_eq ?_
    rw [integral_add hEi (hHi.const_mul (Q * μ)), integral_const_mul]
    dsimp only [X, Y]
    field_simp
  have hH' : H s / μ ^ 2 ≤ CH + C * (X + μ * Y) := by
    refine (div_le_div_of_nonneg_right (hH s hs) hμ₂.le).trans_eq ?_
    rw [integral_add hEi hHi]
    dsimp only [X, Y]
    field_simp
  have hcross : 0 ≤ C * ((Q * μ ^ 2) * X + Y) := by positivity
  have hμY := mul_le_of_le_one_left hY hμ₁
  rw [hsum]
  unfold U
  nlinarith only [hE', hH', hcross, mul_le_mul_of_nonneg_left hμY hC, mul_nonneg hC hY]

end QG.Scalar.Geometry.AuxiliaryPrice
