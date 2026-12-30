import QG.ScalarModel.Observables

/-! An integrable squared spatial envelope bounds the radial profile. -/

open MeasureTheory Metric QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveBallPrice :
    ∃ C > (0:ℝ), ∀ {v : Radial} {f : Space3 → Radial} {w : Space3 → ℝ}
      {m M : ℝ}, 0 ≤ m → 0 ≤ M →
      (∀ y, 0 ≤ w y) → AEStronglyMeasurable w volume → Integrable (fun y => w y ^ 2) →
      (∫ y, w y ^ 2) = volume.real (closedBall (0:Space3) 1) * m ^ 2 →
      Integrable (fun y => (⟪f y,v⟫_ℂ).re) →
      (∫ y, (⟪f y,v⟫_ℂ).re) = volume.real (closedBall (0:Space3) 1) * ‖v‖^2 →
      (∀ y, ‖f y‖ ≤ M * w y / (1+‖y‖)^2) →
      ‖v‖ ≤ C * M * m := by
  let B := volume.real (closedBall (0 : Space3) 1)
  have hB : 0 < B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  let decay (y : Space3) : ℝ := ((1 + ‖y‖) ^ 2)⁻¹
  have hDecayNonneg (y : Space3) : 0 ≤ decay y := by
    dsimp [decay]
    positivity
  have hDecayCont : Continuous decay := by
    apply ((continuous_const.add continuous_norm).pow 2).inv₀
    intro y
    change (1 + ‖y‖) ^ (2 : ℕ) ≠ 0
    positivity
  have hDecayInt : Integrable (fun y => decay y ^ 2) := by
    refine (integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 4)
      (by norm_num [Space3, finrank_euclideanSpace_fin])).congr ?_
    exact ae_of_all _ fun y => by
      change (1 + ‖y‖) ^ (-(4 : ℝ)) = (((1 + ‖y‖) ^ 2)⁻¹) ^ 2
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖), Real.rpow_ofNat, inv_pow, ← pow_mul]
  have hDecayLp : MemLp decay 2 volume :=
    (memLp_two_iff_integrable_sq hDecayCont.aestronglyMeasurable).2 hDecayInt
  let K := Real.sqrt (∫ y, decay y ^ 2)
  refine ⟨(1 + Real.sqrt B * K) / B, div_pos (by positivity) hB, ?_⟩
  intro v f w m M hm hM hwNonneg hwMeas hwInt hwSq hfInt hfIntEq hf
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity
  have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwLp : MemLp w 2 volume := (memLp_two_iff_integrable_sq hwMeas).2 hwInt
  have hProductInt : Integrable (fun y => w y * decay y) :=
    memLp_one_iff_integrable.mp (hwLp.mul hDecayLp)
  have hCauchy : (∫ y, w y * decay y) ≤ Real.sqrt B * m * K := by
    have hwB : (∫ y, w y ^ 2) = B * m ^ 2 := hwSq
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ hwNonneg) (ae_of_all _ hDecayNonneg)
      (by simpa only [ENNReal.ofReal_ofNat] using hwLp)
      (by simpa only [ENNReal.ofReal_ofNat] using hDecayLp)
    simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, hwB, Real.sqrt_mul hB.le,
      Real.sqrt_sq hm] at h
    exact h
  have hIntegral : B * ‖v‖ ^ 2 ≤ (M * ‖v‖) * (∫ y, w y * decay y) := by
    calc
      _ = ∫ y, (⟪f y,v⟫_ℂ).re := hfIntEq.symm
      _ ≤ ∫ y, (M * ‖v‖) * (w y * decay y) := by
        refine integral_mono hfInt (hProductInt.const_mul _) fun y => ?_
        calc
          _ ≤ ‖⟪f y,v⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖f y‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (M * w y / (1 + ‖y‖) ^ 2) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hf y) (norm_nonneg _)
          _ = _ := by simp only [decay, div_eq_mul_inv]; ring
      _ = _ := integral_const_mul _ _
  have hCancel : B * ‖v‖ ≤ M * (Real.sqrt B * m * K) := by
    apply le_of_mul_le_mul_right _ hvPos
    calc
      _ = B * ‖v‖ ^ 2 := by ring
      _ ≤ (M * ‖v‖) * (∫ y, w y * decay y) := hIntegral
      _ ≤ (M * ‖v‖) * (Real.sqrt B * m * K) :=
        mul_le_mul_of_nonneg_left hCauchy (by positivity)
      _ = _ := by ring
  calc
    ‖v‖ ≤ (M * (Real.sqrt B * m * K)) / B :=
      (le_div_iff₀ hB).2 (by simpa only [mul_comm ‖v‖ B] using hCancel)
    _ = (Real.sqrt B * K / B) * M * m := by ring
    _ ≤ (1 + Real.sqrt B * K) / B * M * m := by
      apply mul_le_mul_of_nonneg_right _ hm
      apply mul_le_mul_of_nonneg_right _ hM
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB.le

end QG.Scalar.Measurements.Stations
