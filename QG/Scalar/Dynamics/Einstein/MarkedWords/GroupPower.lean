import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! The second graph of the grouped difference from its two spectral caps. -/

noncomputable section

namespace QG.Scalar.Fields

open Set ScalarModel ScalarModel.BH Recognition QG.Spectral
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false

/-- At the original price the second graph grows with the larger of the
input cap exponent times its graph order and the output cap exponent times two. -/
theorem response_group_cut_power {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {D F q C : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) (hq : 0 ≤ q) (hC : 0 ≤ C) :
    ∃ a ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ (U : Unitary H H),
      (∀ v y, Graph (E.power q) v y → E.graphBound 2 (U v) (C * ‖y‖)) →
      ∀ (j : ℕ) (v z : H.E) {P : ℝ}, ‖v‖ ≤ P → ‖z‖ ≤ P →
        E.P (Iic (D * r j ^ (5/3 : ℝ))) v = v →
        E.P (Iic (F * r j ^ (46/15 : ℝ))) z = z →
        E.graphBound 2 (U v - z) (K * r j ^ a * P) := by
  let a : ℝ := max ((5/3)*q) ((46/15)*2)
  let K : ℝ := C * (1 + D)^q + (1 + F)^(2 : ℝ)
  have ha : 0 ≤ a := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5/3) hq).trans (le_max_left _ _)
  refine ⟨a, ha, K, by dsimp [K]; positivity, ?_⟩
  intro U hPower j v z P hv hz hvCap hzCap
  have hr := r_one_le j
  have hr₀ := zero_le_one.trans hr
  have hP := (norm_nonneg v).trans hv
  have capGraph {B σ m : ℝ} (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hm : 0 ≤ m)
      (hExponent : σ*m ≤ a) {w : H.E} (hw : ‖w‖ ≤ P)
      (hCap : E.P (Iic (B * r j ^ σ)) w = w) :
      E.graphBound m w ((1 + B)^m * r j ^ a * P) := by
    have hRaised := Real.one_le_rpow hr hσ
    have hRaised₀ := zero_le_one.trans hRaised
    obtain ⟨y, hy, hyNorm⟩ := reached_wait_capped_power E hE (mul_nonneg hB hRaised₀) hm hCap
    have hScale : (1 + B * r j ^ σ)^m ≤ (1 + B)^m * r j ^ (σ*m) := by
      rw [Real.rpow_mul hr₀, ← Real.mul_rpow (by positivity : 0 ≤ 1 + B) hRaised₀]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hRaised]) hm
    refine ⟨y, hy, hyNorm.trans ?_⟩
    calc
      _ ≤ ((1 + B)^m * r j ^ (σ*m)) * P := mul_le_mul hScale hw (norm_nonneg w) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr hExponent) (by positivity)) hP
  obtain ⟨y, hy, hyNorm⟩ := capGraph hD (by norm_num) hq (le_max_left _ _) hv hvCap
  obtain ⟨u, hu, huNorm⟩ := hPower v y hy
  obtain ⟨w, hw, hwNorm⟩ := capGraph hF (by norm_num) (by norm_num) (le_max_right _ _) hz hzCap
  refine ⟨u - w, graphSub hu hw, (norm_sub_le _ _).trans ?_⟩
  calc
    _ ≤ C * ((1 + D)^q * r j ^ a * P) + (1 + F)^(2 : ℝ) * r j ^ a * P :=
      add_le_add (huNorm.trans (mul_le_mul_of_nonneg_left hyNorm hC)) hwNorm
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Fields
