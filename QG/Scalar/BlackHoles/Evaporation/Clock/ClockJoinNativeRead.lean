import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCountWindow
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockMergedReadBudget

/-! The native combined-count projection reduces the rejected intensities
of the full merged age section to a finite sum. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic (openingWaveCombine PackedRadialKeys packingTaper)
open scoped ENNReal
open private scale from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperConvolution
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention

namespace QG.Scalar.Evaporation.ClockJoinNativeRead

open ClockJoinCoherentCoordinates ClockJoinCountWindow ClockJoinReachedBudget
open ClockAngularFourierLp

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

private abbrev Input := Lp (J).total.E 2 (volume : Measure ℝ)

/-- The merged read on a vector fixed by the joint native cutoff pays
the finite rejected intensity with the actual count ceiling. -/
theorem merge_sq_le_of_native_count_cap (a b : ℝ) (v : (J).total.E) (cap : ℕ)
    (hv : nativeJointCutoff x h s cap v = v) :
    ‖(J).mix a v - (J).mix b v‖ ^ 2 ≤
      (4 * (cap : ℝ)) * ∑ j ∈ Finset.range (cap + 1), rejectedIntensity x h s a b v j :=
  merge_sq_le_of_count_cap x h s a b v cap fun j hj =>
    physicalInputCoordinates_supported x h s cap j hj v hv

private theorem weightedIntensity_hasSum (a b : ℝ) (v : (J).total.E) (cap : ℕ)
    (hv : nativeJointCutoff x h s cap v = v) :
    HasSum (fun j : ℕ => (4 * (j : ℝ)) * rejectedIntensity x h s a b v j)
      (∑ j ∈ Finset.range (cap + 1), (4 * (j : ℝ)) * rejectedIntensity x h s a b v j) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hAbove : cap < j := by
    simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
  simp [rejectedIntensity, physicalInputCoordinates_supported x h s cap j hAbove v hv]

private theorem shiftBudget (cap : ℕ) (u : Input x h s) (δ : ℝ)
    (hCap : ∀ᵐ t ∂volume, nativeJointCutoff x h s cap (u t) = u t)
    {B : ℝ → ℝ}
    (hI : ∀ᵐ t ∂volume,
      let intensity := rejectedIntensity x h s (t - opens s - δ) (t - opens s) (u (t - δ))
      (∑ j ∈ Finset.range (cap + 1), (4 * (j : ℝ)) * intensity j) ≤ B t) :
    ∀ᵐ t ∂volume,
      let intensity := rejectedIntensity x h s (t - opens s - δ) (t - opens s) (u (t - δ))
      Summable (fun j : ℕ => (4 * (j : ℝ)) * intensity j) ∧
        (∑' j : ℕ, (4 * (j : ℝ)) * intensity j) ≤ B t := by
  have hShift : ∀ᵐ t ∂volume,
      nativeJointCutoff x h s cap (u (t - δ)) = u (t - δ) :=
    (measurePreserving_sub_right volume δ).quasiMeasurePreserving.ae hCap
  filter_upwards [hI, hShift] with t ht htCap
  have hSum := weightedIntensity_hasSum x h s
    (t - opens s - δ) (t - opens s) (u (t - δ)) cap htCap
  exact ⟨hSum.summable, hSum.tsum_eq.trans_le ht⟩

/-- A finite intensity budget bounds the original translated-age
difference on the whole Lebesgue line. -/
theorem shiftDifference_sq_le_of_native_cutoff (cap : ℕ) (u : Input x h s) (δ : ℝ)
    (hCap : ∀ᵐ t ∂volume, nativeJointCutoff x h s cap (u t) = u t)
    {B : ℝ → ℝ} (hB : Integrable B)
    (hI : ∀ᵐ t ∂volume,
      let intensity := rejectedIntensity x h s (t - opens s - δ) (t - opens s) (u (t - δ))
      (∑ j ∈ Finset.range (cap + 1), (4 * (j : ℝ)) * intensity j) ≤ B t) :
    (∫ t, ‖ClockTaperedJoin.shiftDifference x h s u (t, δ)‖ ^ 2) ≤ ∫ t, B t :=
  shiftDifference_sq_le x h s u δ hB
    (shiftBudget x h s cap u δ hCap hI)

/-- The original finite packed read on the actual merged section,
with the finite rejected-intensity budget supplied at both cuts. -/
theorem finite_read_of_native_cutoff
    (K : PackedRadialKeys s) (hs : 0 < reserve s) {d : ℝ} (hd : 0 < d) (n cap : ℕ)
    (u freqRef ageRef : Input x h s) (hu : Integrable (⇑u))
    (hCap : ∀ᵐ t ∂volume, nativeJointCutoff x h s cap (u t) = u t)
    (hFreq : ∀ᵐ k ∂volume, reserve s / 10 < |k - reserve s| → angular freqRef k = 0)
    (hAge : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, ageRef t = 0)
    {ε : ℝ} (hBudget : ∀ᵐ δ ∂(volume.restrict {δ : ℝ | |δ| ≤ d}),
      ∃ B : ℝ → ℝ, Integrable B ∧ (∫ t, B t) ≤ ε ∧ ∀ᵐ t ∂volume,
        let intensity := rejectedIntensity x h s (t - opens s - δ) (t - opens s) (u (t - δ))
        (∑ j ∈ Finset.range (cap + 1), (4 * (j : ℝ)) * intensity j) ≤ B t) :
    let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖
    let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
      ∫ t, |t| ^ n * ‖Driven.Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖)
    let v := angular (ClockJoinedPlateau.joinedLp x h s u)
    (∫ k, ‖v k - ClockPackedVectorRetention.projected K v k‖ ^ 2) ≤
      12 * Real.sqrt (2 * (‖u - freqRef‖ ^ 2 + A * (A * max 0 ε + B * (4 * ‖u‖ ^ 2)))) * ‖u‖ +
        4 * ‖u - ageRef‖ ^ 2 := by
  apply ClockMergedReadBudget.finite_read_of_rejected_intensity x h s K hs hd n u freqRef ageRef
    hu hFreq hAge
  filter_upwards [hBudget] with δ hδ
  obtain ⟨B, hBI, hBA, hTest⟩ := hδ
  exact ⟨B, hBI, hBA, shiftBudget x h s cap u δ hCap hTest⟩

end QG.Scalar.Evaporation.ClockJoinNativeRead
