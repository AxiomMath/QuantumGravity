import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinReachedBudget
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrejoinMargin

/-! Bounds for the original finite packed read from pre-join frequency,
reached one-body intensities and age budgets on the same column. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic (openingWaveCombine scaledPackingTaper PackedRadialKeys packingTaper)
open private scale from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperConvolution
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private norm_sq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp

namespace QG.Scalar.Evaporation.ClockMergedReadBudget

open ClockAngularFourierLp ClockJoinReachedBudget ClockJoinedPlateau ClockPrejoinMargin

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

private abbrev Input := Lp (J).total.E 2 (volume : Measure ℝ)

/-- The finite reconstruction on the original merged column uses
the integrated rejection budgets at both delayed cuts, a reference
with the pre-join frequency ceiling and a reference on the age window. -/
theorem finite_read_of_rejected_intensity
    (K : PackedRadialKeys s) (hs : 0 < reserve s) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (u freqRef ageRef : Input x h s) (hu : Integrable (⇑u))
    (hFreq : ∀ᵐ k ∂volume, reserve s / 10 < |k - reserve s| → angular freqRef k = 0)
    (hAge : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, ageRef t = 0)
    {ε : ℝ} (hBudget : ∀ᵐ δ ∂(volume.restrict {δ : ℝ | |δ| ≤ d}),
      ∃ B : ℝ → ℝ, Integrable B ∧ (∫ t, B t) ≤ ε ∧ ∀ᵐ t ∂volume,
        let intensity := rejectedIntensity x h s (t - opens s - δ) (t - opens s) (u (t - δ))
        Summable (fun j : ℕ => (4 * (j : ℝ)) * intensity j) ∧
          (∑' j : ℕ, (4 * (j : ℝ)) * intensity j) ≤ B t) :
    let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖
    let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
      ∫ t, |t| ^ n * ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖)
    let v := angular (joinedLp x h s u)
    (∫ k, ‖v k - ClockPackedVectorRetention.projected K v k‖ ^ 2) ≤
      12 * Real.sqrt (2 * (‖u - freqRef‖ ^ 2 + A * (A * max 0 ε + B * (4 * ‖u‖ ^ 2)))) * ‖u‖ +
        4 * ‖u - ageRef‖ ^ 2 := by
  have hShort : ∀ᵐ δ ∂(volume.restrict {δ : ℝ | |δ| ≤ d}),
      (∫ t, ‖ClockTaperedJoin.shiftDifference x h s u (t,δ)‖ ^ 2) ≤ ε := by
    filter_upwards [hBudget] with δ hδ
    obtain ⟨B, hBI, hBA, hTest⟩ := hδ
    exact (shiftDifference_sq_le x h s u δ hBI hTest).trans hBA
  have hTaper := output_taper_sq_le x h s hs hu hd n hShort
  have hFreq' := prejoin_taper_sq_le hs u freqRef hFreq
  have hRead := finite_read_error x h s K hs u ageRef hAge
  let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖
  let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
    ∫ t, |t| ^ n * ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖)
  let v := angular (joinedLp x h s u)
  have hTaper' :
      (∫ k, ‖(1 - scaledPackingTaper s k) • v k‖ ^ 2) ≤
       2 * (‖u - freqRef‖ ^ 2 + A * (A * max 0 ε + B * (4 * ‖u‖ ^ 2))) := by
    refine hTaper.trans ?_
    change 2 * ((∫ k, ‖(1 - scaledPackingTaper s k) • angular u k‖ ^ 2) +
         A * (A * max 0 ε + B * (4 * ∫ t, ‖u t‖ ^ 2))) ≤ _
    rw [← norm_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add hFreq' le_rfl) (by norm_num)
  exact hRead.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTaper') (show (0 : ℝ) ≤ 12 by norm_num))
      (norm_nonneg u)) le_rfl)

end QG.Scalar.Evaporation.ClockMergedReadBudget
