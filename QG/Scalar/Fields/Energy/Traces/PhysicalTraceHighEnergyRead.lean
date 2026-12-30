import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceGerm

/-! The bounded upper-band read into the physical native energy chart. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Fields

open ScalarModel Boson
open private energyAmp energy_valid band_support from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private weighted_norm from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal

set_option maxHeartbeats 1000000

private def highSet (b : ℝ) : Set Space3 := {k | ‖k‖ ≤ b ^ 2}

private theorem highSet_measurable (b : ℝ) : MeasurableSet (highSet b) :=
  measurableSet_le measurable_norm measurable_const

private def highFactor (b : ℝ) : Space3 → ℝ := (highSet b).indicator fun _ => 1

private theorem highFactor_measurable (b : ℝ) : Measurable (highFactor b) :=
  measurable_const.indicator (highSet_measurable b)

private theorem highFactor_bound (b : ℝ) (k : Space3) : |highFactor b k| ≤ 1 := by
  by_cases hk : k ∈ highSet b
  · simp [highFactor, indicator_of_mem hk]
  · simp [highFactor, indicator_of_notMem hk]

private def highScreen (b : ℝ) : screenSpace →L[ℝ] screenSpace :=
  normalTraceWeight (highFactor_measurable b) zero_le_one (highFactor_bound b)

private theorem highScreen_rep (b : ℝ) (x : screenSpace) :
    frameRep (highScreen b x) =ᵐ[volume] registeredTrace_highBand b (frameRep x) := by
  refine (normalTrace_weight_rep (highFactor_measurable b) zero_le_one (highFactor_bound b) x).trans ?_
  apply Eventually.of_forall
  intro k
  by_cases hk : k ∈ highSet b
  · change (↑(highFactor b k) : ℂ) • frameRep x k = (highSet b).indicator (frameRep x) k
    simp [highFactor, indicator_of_mem hk]
  · change (↑(highFactor b k) : ℂ) • frameRep x k = (highSet b).indicator (frameRep x) k
    simp [highFactor, indicator_of_notMem hk]

/-- The unweighted band projection on the same screened space as the
two white contractions. -/
def signedFreeNativeHighBand (b : ℝ) : screenSpace →L[ℝ] SignedFreeNativeBand b :=
  (screenSpace.subtypeL.comp (highScreen b)).codRestrict _ fun x => by
    refine ⟨(highScreen b x).2, ?_⟩
    filter_upwards [highScreen_rep b x] with k hk h
    change frameRep (highScreen b x) k = 0
    rw [hk]
    exact indicator_of_notMem (show k ∉ highSet b from h) (frameRep x)

theorem signedFreeNativeHighBand_read (b : ℝ) (x : screenSpace) :
    frameRep (signedFreeNativeHighBand b x) =ᵐ[volume]
      registeredTrace_highBand b (frameRep x) :=
  highScreen_rep b x

private theorem signedFreeNativeEnergyRead_bound (b : ℝ) (x : SignedFreeNativeBand b) :
    ‖signedFreeNativeEnergyRead b x‖ ≤ |b| * ‖x‖ := by
  let w (k : Space3) := min |b| (Real.sqrt ‖k‖)
  have hw : Measurable w := measurable_const.min (Real.continuous_sqrt.measurable.comp measurable_norm)
  have hW (k : Space3) : |w k| ≤ |b| := by
    rw [abs_of_nonneg (le_min (abs_nonneg _) (Real.sqrt_nonneg _))]
    exact min_le_left _ _
  have hx : Amplitude (frameRep x) := by
    let u : screenSpace := ⟨x, x.2.1⟩
    exact screen_valid u
  have he : energyAmp (frameRep x) =ᵐ[volume] weightAmp w (frameRep x) := by
    filter_upwards [band_support x] with k hk
    by_cases hb : ‖k‖ ≤ b ^ 2
    · have h := (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq_eq_abs b)
      simp only [energyAmp, weightAmp, w, min_eq_right h]
    · simp only [energyAmp, weightAmp, hk (lt_of_not_ge hb), smul_zero]
  have hn : normAmp (frameRep x) = ‖x‖ := by
    let u : screenSpace := ⟨x, x.2.1⟩
    exact (ampLp_norm hx).symm.trans (congrArg norm (screen_rep u))
  rw [signedFreeNativeEnergyRead_norm]
  change normAmp (energyAmp (frameRep x)) ≤ _
  have hnorm : normAmp (energyAmp (frameRep x)) = normAmp (weightAmp w (frameRep x)) :=
    congrArg (fun a : ℂ => (Real.sqrt a.re)) (realFrame_pair_congr he he)
  rw [hnorm, ← hn]
  exact weighted_norm hw (abs_nonneg _) hW hx

/-- Apply the same upper cutoff before taking the energy coordinate. -/
def signedFreeNativeHighEnergy (b : ℝ) : screenSpace →L[ℝ] SignedFreeNativeEnergy b :=
  ((signedFreeNativeEnergyRead b).rangeRestrict.mkContinuous |b|
    (signedFreeNativeEnergyRead_bound b)).comp (signedFreeNativeHighBand b)

theorem signedFreeNativeHighEnergy_norm (b : ℝ) : ‖signedFreeNativeHighEnergy b‖ ≤ |b| := by
  apply opNorm_le_bound _ (abs_nonneg _)
  intro x
  refine (signedFreeNativeEnergyRead_bound b (signedFreeNativeHighBand b x)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change ‖highScreen b x‖ ≤ ‖x‖
  simpa only [highScreen, one_mul] using
    normalTrace_weight_bound (highFactor_measurable b) zero_le_one (highFactor_bound b) x

theorem signedFreeNativeHighEnergy_read (b : ℝ) (x : screenSpace) :
    signedFreeNativeEnergyRep (signedFreeNativeHighEnergy b x) =ᵐ[volume]
      registeredTrace_highBand b (frameRep x) :=
  (signedFreeNativeEnergyRep_read (signedFreeNativeHighBand b x)).trans
    (signedFreeNativeHighBand_read b x)

end QG.Scalar.Fields
