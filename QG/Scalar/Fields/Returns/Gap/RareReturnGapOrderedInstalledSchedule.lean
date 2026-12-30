import QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

/-! The fixed-radius polynomial shell and energy prices on the selected
logarithmic prefix contribute only subpower factors. -/

noncomputable section

open Filter
namespace QG.Scalar.Fields
open ScalarModel
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapLogWidth gapLogWidth_prefix gapLogWidth_subpower gapLogPrefix_subpower
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

/-- A bound on every selected shell width of either colour through the canonical
logarithmic prefix, from the actual stage thresholds. -/
theorem rareReturn_ordered_logPrefix_width (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t) :
    ∀ᶠ L : ℝ in atTop,
      ∀ a < rareReturn_gapLogPrefix L, gapStageWidth D (cutDyad D.first a) ≤ gapLogWidth L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((2 : ℝ)^D.first)]
    with L hL hFirst
  exact fun _ ha => gapLogWidth_prefix D T h₃ hGrow hStage (by linarith) hFirst ha

/-- The two colour cardinalities, any fixed shell-width power and the
three-particle energy weight together are subpower. A separate
subpower input norm or prefactor can be included as `F`. -/
theorem rareReturn_ordered_logPrefix_subpower {F : ℝ → ℝ}
    (hF : subpower atTop id F 0) {A d p : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (hp : 0 ≤ p) :
    subpower atTop id (fun L : ℝ =>
      |F L| * (rareReturn_gapLogPrefix L : ℝ)^2 * gapLogWidth L ^ d *
        (1+A*gapLogWidth L*(1+8*gapLogWidth L))^p) 0 := by
  intro ε hε
  let δ := ε/(4+d+2*p)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let C := (1+9*A)^p
  filter_upwards [hF δ hδ, gapLogWidth_subpower δ hδ, gapLogPrefix_subpower δ hδ,
    eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hδ).eventually_ge_atTop C]
    with L hf hw hn hL hC
  have hL₀ : 0 < L := by linarith
  let W := gapLogWidth L
  have hW₁ : 1 ≤ W := by
    dsimp only [W, gapLogWidth]
    have hlog : 0 ≤ 3*Real.log L/Real.log 2 := by positivity [Real.log_nonneg hL]
    linarith
  have hW₀ : 0 ≤ W := zero_le_one.trans hW₁
  have hN : 0 ≤ (rareReturn_gapLogPrefix L : ℝ) := Nat.cast_nonneg _
  simp only [id_eq, zero_add, abs_of_nonneg hN] at hf hw hn
  have hw' : W ≤ L^δ := (le_abs_self W).trans hw
  have hEn : 1+A*W*(1+8*W) ≤ (1+9*A)*W^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hW₁ (show 0 ≤ A*W by positivity),
      mul_le_mul_of_nonneg_left hW₁ hW₀, hW₁]
  have hb : (1+A*W*(1+8*W))^p ≤ C*(L^δ)^(2*p) := by
    calc
      _ ≤ ((1+9*A)*W^2)^p := Real.rpow_le_rpow (by positivity) hEn hp
      _ = C*W^(2*p) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg W), ← Real.rpow_natCast W 2,
          ← Real.rpow_mul hW₀]
        norm_num [C]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hW₀ hw' (by positivity)) (by dsimp only [C]; positivity)
  rw [id, zero_add, abs_of_nonneg (by positivity)]
  calc
    _ ≤ L^δ * (L^δ)^2 * (L^δ)^d * (C*(L^δ)^(2*p)) := by
      gcongr
    _ ≤ L^δ * (L^δ)^2 * (L^δ)^d * (L^δ*(L^δ)^(2*p)) := by
      gcongr
    _ = L^ε := by
      rw [← Real.rpow_natCast (L^δ) 2]
      simp only [← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]
      congr 1
      dsimp only [δ]
      field_simp [show (4+d+2*p) ≠ 0 by positivity]
      ring

end QG.Scalar.Fields
