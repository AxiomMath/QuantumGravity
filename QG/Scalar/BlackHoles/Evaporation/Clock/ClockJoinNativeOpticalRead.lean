import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinNativeRead
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalRejection

/-! The optical intensity of the native age section controls the complete
finite packed read through the sharp threshold comparison. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic (openingWaveCombine PackedRadialKeys packingTaper)
open scoped ENNReal
open private scale from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperConvolution
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention

namespace QG.Scalar.Evaporation.ClockJoinNativeOpticalRead

open ClockJoinCountWindow ClockJoinNativeRead ClockJoinOpticalRejection
open ClockAngularFourierLp

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

private abbrev Input := Lp (J).total.E 2 (volume : Measure ℝ)

/-- The original finite packed read on the actual merged section,
with the smooth optical intensities supplied at both cuts. -/
theorem finite_read_of_optical_intensity
    (K : PackedRadialKeys s) (hs : 0 < reserve s) {d : ℝ} (hd : 0 < d) (n cap : ℕ)
    (u freqRef ageRef : Input x h s) (hu : Integrable (⇑u))
    (hCap : ∀ᵐ t ∂volume, nativeJointCutoff x h s cap (u t) = u t)
    (hFreq : ∀ᵐ k ∂volume, reserve s / 10 < |k - reserve s| → angular freqRef k = 0)
    (hAge : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, ageRef t = 0)
    {ε : ℝ} (hBudget : ∀ᵐ δ ∂(volume.restrict {δ : ℝ | |δ| ≤ d}),
      ∃ B : ℝ → ℝ, Integrable B ∧ (∫ t, B t) ≤ ε ∧ ∀ᵐ t ∂volume,
        let intensity := opticalIntensity x h s (t - opens s - δ) (t - opens s) (u (t - δ))
        (∑ j ∈ Finset.range (cap + 1), (8 * (j : ℝ)) * intensity j) ≤ B t) :
    let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖
    let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
      ∫ t, |t| ^ n * ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖)
    let v := angular (ClockJoinedPlateau.joinedLp x h s u)
    (∫ k, ‖v k - ClockPackedVectorRetention.projected K v k‖ ^ 2) ≤
      12 * Real.sqrt (2 * (‖u - freqRef‖ ^ 2 + A * (A * max 0 ε + B * (4 * ‖u‖ ^ 2)))) * ‖u‖ +
        4 * ‖u - ageRef‖ ^ 2 := by
  apply finite_read_of_native_cutoff x h s K hs hd n cap u freqRef ageRef hu hCap hFreq hAge
  filter_upwards [hBudget] with δ hδ
  obtain ⟨B, hBI, hBA, hTest⟩ := hδ
  refine ⟨B, hBI, hBA, ?_⟩
  filter_upwards [hTest] with t ht
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) ht
  have h := rejectedIntensity_le_optical x h s (t - opens s - δ) (t - opens s) (u (t - δ)) j
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * (j : ℝ))).trans_eq ?_
  ring

end QG.Scalar.Evaporation.ClockJoinNativeOpticalRead
