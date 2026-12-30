import QG.Scalar.Geometry.Flow.ReadingVolterra

/-! Closing the coupled signed longitudinal and angular-mean budgets. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- If the first spatial rate (W) and the angular mean rate (B)
satisfy their two signed characteristic/Duhamel inequalities, their
normalized sum grows with coefficient (C(1+Qmu^2)). -/
theorem carrier_longitudinal_budget_bound {μ Q C CW CB T : ℝ}
    (hμ : 0 < μ) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hCW : 0 ≤ CW) (hCB : 0 ≤ CB)
    (W B : ℝ → ℝ) (hcW : ContinuousOn W (Ioo (-T) T)) (hcB : ContinuousOn B (Ioo (-T) T))
    (hpos : ∀ t ∈ Ioo (-T) T, 0 ≤ W t ∧ 0 ≤ B t)
    (hW : ∀ t ∈ Ioo (-T) T, W t ≤ CW * μ + C * Q * μ * ∫ u in Ι 0 t, B u)
    (hB : ∀ t ∈ Ioo (-T) T, B t ≤ CB * μ ^ 2 + C * μ * ∫ u in Ι 0 t, W u)
    {t : ℝ} (ht : |t| < T) :
    W t / μ + B t / μ ^ 2 ≤ (CW + CB) * Real.exp (C * (1 + Q * μ ^ 2) * |t|) := by
  let U (s : ℝ) := W s / μ + B s / μ ^ 2
  have hμ₂ := sq_pos_of_pos hμ
  have hQ₂ : 0 ≤ Q * μ ^ 2 := mul_nonneg hQ hμ₂.le
  have hU (s : ℝ) (hs : s ∈ Ioo (-T) T) : 0 ≤ U s :=
    add_nonneg (div_nonneg (hpos s hs).1 hμ.le) (div_nonneg (hpos s hs).2 hμ₂.le)
  change U t ≤ _
  apply QG.Scalar.Geometry.Dirichlet.volterra_bound_signed (add_nonneg hCW hCB)
    (mul_nonneg hC (by positivity)) hU ((hcW.div_const μ).add (hcB.div_const (μ ^ 2))) _ ht
  intro s hs
  have hIcc : uIcc 0 s ⊆ Ioo (-T) T := by
    have hT := (abs_nonneg t).trans_lt ht
    intro y hy
    exact ⟨(lt_min (neg_lt_zero.mpr hT) hs.1).trans_le hy.1,
      hy.2.trans_lt (max_lt hT hs.2)⟩
  have hIoc : Ι 0 s ⊆ Ioo (-T) T := uIoc_subset_uIcc.trans hIcc
  have hWint := intervalIntegrable_iff.mp ((hcW.mono hIcc).intervalIntegrable (μ := volume))
  have hBint := intervalIntegrable_iff.mp ((hcB.mono hIcc).intervalIntegrable (μ := volume))
  let X := (∫ u in Ι 0 s, W u) / μ
  let Y := (∫ u in Ι 0 s, B u) / μ ^ 2
  have hX : 0 ≤ X := div_nonneg (setIntegral_nonneg measurableSet_uIoc fun y hy =>
    (hpos y (hIoc hy)).1) hμ.le
  have hY : 0 ≤ Y := div_nonneg (setIntegral_nonneg measurableSet_uIoc fun y hy =>
    (hpos y (hIoc hy)).2) hμ₂.le
  have hsum : |∫ u in 0..s, U u| = X + Y := by
    rw [intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg
      (setIntegral_nonneg measurableSet_uIoc fun y hy => hU y (hIoc hy))]
    unfold U X Y
    rw [integral_add (hWint.div_const _) (hBint.div_const _), integral_div,
      integral_div]
  have hW' : W s / μ ≤ CW + C * (Q * μ ^ 2) * Y := by
    calc
      _ ≤ (CW * μ + C * Q * μ * ∫ u in Ι 0 s, B u) / μ :=
        div_le_div_of_nonneg_right (hW s hs) hμ.le
      _ = _ := by dsimp only [Y]; field_simp
  have hB' : B s / μ ^ 2 ≤ CB + C * X := by
    calc
      _ ≤ (CB * μ ^ 2 + C * μ * ∫ u in Ι 0 s, W u) / μ ^ 2 :=
        div_le_div_of_nonneg_right (hB s hs) hμ₂.le
      _ = _ := by dsimp only [X]; field_simp
  rw [hsum]
  have hcross : 0 ≤ C * ((Q * μ ^ 2) * X + Y) := by positivity
  unfold U
  linarith only [hW', hB', hcross]

end QG.Scalar.Geometry.AuxiliaryPrice
