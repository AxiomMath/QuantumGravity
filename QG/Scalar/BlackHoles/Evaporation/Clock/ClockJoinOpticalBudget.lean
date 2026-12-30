import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinNativeOpticalRead

/-! One fixed optical allowance on the original age section suffices for
every short convolution delay. Its old and new terms use the opposite
endpoints of the same clock margin. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 750000

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open QG.Scalar.Microscopic (openingWaveCombine PackedRadialKeys packingTaper)
open QG.Scalar.Binding.PressureHardExterior
open scoped ComplexOrder ENNReal InnerProductSpace

open private scale from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperConvolution
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention

namespace QG.Scalar.Evaporation.ClockJoinOpticalBudget

open ClockAngularFourierLp ClockJoinOneParticle ClockJoinCoherentCoordinates ClockJoinCountWindow
open ClockJoinOpticalRejection ClockJoinNativeOpticalRead
open private old new tensorGenerator_mono from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private sandwich_mono from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private diag_mono diag_smul from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison

/-- Smooth rejected intensity over the whole allowed date margin. -/
def opticalMarginRejection (c : Constants) (s : IdleLaw.Setting) (b m : ℝ) :
    Op (WaveInputs PhysicalModes) :=
  sandwich old (1 - openingOptical c s (b + m)) + sandwich new (openingOptical c s (b - m))

private theorem opticalRejection_le_margin (c : Constants) (s : IdleLaw.Setting)
    {a b m : ℝ} (h : a ∈ Icc (b - m) (b + m)) :
    opticalRejection c s a ≤ opticalMarginRejection c s b m :=
  add_le_add (sandwich_mono old (sub_le_sub_left (openingOptical_antitone c s h.2) _))
    (sandwich_mono new (openingOptical_antitone c s h.1))

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

private abbrev Input := Lp (J).total.E 2 (volume : Measure ℝ)

/-- The one-body margin, summed over every occupied leg in the count. -/
def opticalMarginIntensity (b m : ℝ) (v : (J).total.E) (n : ℕ) : ℝ :=
  let w := physicalInputCoordinates x h s v n
  (⟪w, tensorGenerator physicalModel (opticalMarginRejection c s b m) n w⟫_ℂ).re

private theorem opticalIntensity_le_margin
    {a₁ a₂ b m : ℝ} (h₁ : a₁ ∈ Icc (b - m) (b + m)) (h₂ : a₂ ∈ Icc (b - m) (b + m))
    (v : (J).total.E) (n : ℕ) :
    opticalIntensity x h s a₁ a₂ v n ≤ 2 * opticalMarginIntensity x h s b m v n := by
  have hOrder := add_le_add (opticalRejection_le_margin c s h₁)
    (opticalRejection_le_margin c s h₂)
  rw [← two_smul ℝ] at hOrder
  have hGen := tensorGenerator_mono physicalModel hOrder n
  rw [tensorGenerator_real_smul] at hGen
  have hDiag := diag_mono hGen (physicalInputCoordinates x h s v n)
  rw [smul_apply, diag_smul] at hDiag
  exact hDiag

/-- An integrable budget on the unshifted section controls the actual
packed read for every short delay. The budget is chosen once at the
two ends of the prescribed margin. -/
theorem finite_read_of_fixed_optical_margin
    (K : PackedRadialKeys s) (hs : 0 < reserve s) {d : ℝ} (hd : 0 < d) (n cap : ℕ)
    (u freqRef ageRef : Input x h s) (hu : Integrable (⇑u))
    (hCap : ∀ᵐ t ∂volume, nativeJointCutoff x h s cap (u t) = u t)
    (hFreq : ∀ᵐ k ∂volume, reserve s / 10 < |k - reserve s| → angular freqRef k = 0)
    (hAge : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, ageRef t = 0)
    {ε : ℝ} (G : ℝ → ℝ) (hG : Integrable G) (hPrice : (∫ t, G t) ≤ ε)
    (hBudget : ∀ᵐ t ∂volume, ∑ j ∈ Finset.range (cap + 1),
      (16 * (j : ℝ)) * opticalMarginIntensity x h s (t - opens s) d (u t) j ≤ G t) :
    let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖
    let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
      ∫ t, |t| ^ n * ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖)
    let v := angular (ClockJoinedPlateau.joinedLp x h s u)
    (∫ k, ‖v k - ClockPackedVectorRetention.projected K v k‖ ^ 2) ≤
      12 * Real.sqrt (2 * (‖u - freqRef‖ ^ 2 + A * (A * max 0 ε + B * (4 * ‖u‖ ^ 2)))) * ‖u‖ +
        4 * ‖u - ageRef‖ ^ 2 := by
  apply finite_read_of_optical_intensity x h s K hs hd n cap u freqRef ageRef hu hCap hFreq hAge
  have hSet : MeasurableSet {δ : ℝ | |δ| ≤ d} := measurableSet_le (continuous_abs.measurable)
    measurable_const
  filter_upwards [ae_restrict_mem hSet] with δ hδ
  have hδ' : -d ≤ δ ∧ δ ≤ d := abs_le.mp hδ
  refine ⟨fun t => G (t - δ), hG.comp_sub_right δ, ?_, ?_⟩
  · rwa [integral_sub_right_eq_self G δ]
  · have hShift := (measurePreserving_sub_right volume δ).quasiMeasurePreserving.ae hBudget
    filter_upwards [hShift] with t ht
    let b := t - δ - opens s
    have ha₁ : t - opens s - δ ∈ Icc (b - d) (b + d) := by
      constructor <;> dsimp [b] <;> linarith only [hd]
    have ha₂ : t - opens s ∈ Icc (b - d) (b + d) := by
      constructor <;> dsimp [b] <;> linarith only [hδ'.1, hδ'.2]
    refine (Finset.sum_le_sum fun j _ => ?_).trans ht
    exact (mul_le_mul_of_nonneg_left (opticalIntensity_le_margin x h s ha₁ ha₂
      (u (t - δ)) j) (by positivity : 0 ≤ 8 * (j : ℝ))).trans_eq (by ring)

end QG.Scalar.Evaporation.ClockJoinOpticalBudget
