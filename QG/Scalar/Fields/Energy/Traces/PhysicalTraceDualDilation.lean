import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeDualSymbol
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedStage
import QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick

/-! Physical dilation of the upper-band energy dual on the original one-body measure. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Scalar.Geometry
open ScalarModel.BH (Schedule length r frequency scaledEdge)
open private nativeLength_pos from QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
open QG.Scalar.Laboratory
open PhysicalCorrectionLabelProduct PhysicalCorrectionWeightedLabel PhysicalEnergyWindow
open private amplitudeLabel amplitudeLabel_ae amplitudeLabel_norm from
  QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionWeightedLabel
open private oneBody_fst_ae CorrectionBand from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleBand
open private nativeCoord_support from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffLegs
open private energy_coord_valid energyAmp_eq from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
open private normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private dilate_congr_amp dilate_smul_amp dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weight_measurable weight_bounds from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedStage
open private energyAmp energy_valid band_support from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns

set_option maxHeartbeats 1800000

private def closureBand (b : ℝ) (z : PhysicalTraceEnergyClosure b) : CorrectionBand b := by
  refine ⟨z, ?_⟩
  have hSub : (SignedFreeNativeEnergy b : Set RealFrameAmbient) ⊆
      (faceOneBodyBand {k : Space3 | ‖k‖ ≤ b ^ 2} : Set RealFrameAmbient) := by
    intro x hx
    let u : SignedFreeNativeEnergy b := ⟨x, hx⟩
    exact ⟨(energy_coord_valid u).2, (nativeCoord_support u).mono fun _ h hk => h (lt_of_not_ge hk)⟩
  exact closure_minimal hSub (faceOneBodyBand_closed _) z.2

private theorem closureBand_valid {b : ℝ} (z : PhysicalTraceEnergyClosure b) :
    Amplitude (frameRep (z : RealFrameAmbient)) :=
  faceOneBodyBand_valid (closureBand b z)

private def physicalDualDilation (b : ℝ) {L : ℝ} (hL : 0 < L) :
    PhysicalTraceEnergyClosure b →ₗᵢ[ℝ] OneParticleLabel where
  toFun z := amplitudeLabel (dilate_valid hL (closureBand_valid z))
  map_add' v w := by
    apply Lp.ext
    have h := dilate_congr_amp hL (frameRep_add (v : RealFrameAmbient) (w : RealFrameAmbient))
    rw [dilate_add_amp] at h
    filter_upwards [amplitudeLabel_ae (dilate_valid hL (closureBand_valid (v+w))),
      amplitudeLabel_ae (dilate_valid hL (closureBand_valid v)),
      amplitudeLabel_ae (dilate_valid hL (closureBand_valid w)),
      Lp.coeFn_add (amplitudeLabel (dilate_valid hL (closureBand_valid v)))
        (amplitudeLabel (dilate_valid hL (closureBand_valid w))),
      oneBody_fst_ae h] with p h₀ h₁ h₂ h₃ h₄
    rw [h₀, h₃]
    change _ = (amplitudeLabel (dilate_valid hL (closureBand_valid v)) : Modes 1 → ℂ) p +
      (amplitudeLabel (dilate_valid hL (closureBand_valid w)) : Modes 1 → ℂ) p
    rw [h₁, h₂]
    exact congrFun h₄ (p.2 0)
  map_smul' a v := by
    apply Lp.ext
    have h := dilate_congr_amp hL (frameRep_smul (a : ℂ) (v : RealFrameAmbient))
    rw [dilate_smul_amp] at h
    filter_upwards [amplitudeLabel_ae (dilate_valid hL (closureBand_valid (a • v))),
      amplitudeLabel_ae (dilate_valid hL (closureBand_valid v)),
      Lp.coeFn_smul a (amplitudeLabel (dilate_valid hL (closureBand_valid v))),
      oneBody_fst_ae h] with p h₀ h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₀, h₂]
    change _ = a • (amplitudeLabel (dilate_valid hL (closureBand_valid v)) : Modes 1 → ℂ) p
    rw [h₁]
    exact congrFun h₃ (p.2 0)
  norm_map' z := by
    change ‖amplitudeLabel (dilate_valid hL (closureBand_valid z))‖ = ‖z‖
    rw [amplitudeLabel_norm, normAmp_dilate hL, ← ampLp_norm (closureBand_valid z)]
    change ‖ampLp (frameRep (closureBand b z : RealFrameAmbient))‖ = ‖z‖
    rw [QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep (closureBand b z)]
    rfl

/-- The laboratory free leg uses the same dilation as the physical
coherent mesh. This is a real-linear isometry into the original
momentum and spin label measure. -/
def physicalTraceDualDilation (b : ℝ) {L : ℝ} (hL : 0 < L) :
    PhysicalTraceEnergyClosure b →L[ℝ] OneParticleLabel :=
  (physicalDualDilation b hL).toContinuousLinearMap

theorem physicalTrace_dualDilation_ae {b L : ℝ} (hL : 0 < L) (z : PhysicalTraceEnergyClosure b) :
    (physicalTraceDualDilation b hL z : Modes 1 → ℂ) =ᵐ[dm 1]
      fun p => dilate L (frameRep (z : RealFrameAmbient)) (p.1 0) (p.2 0) :=
  amplitudeLabel_ae (dilate_valid hL (closureBand_valid z))

private theorem physicalTrace_activeWeight_on_band (c : Constants) (s : Schedule) (j : ℕ) (k : Space3)
    (hk : ‖length c (r j) • k‖ ≤ (s.band j)^2) :
    r j * Real.sqrt (activeWeight c s j k) = Real.sqrt ‖length c (r j) • k‖ := by
  have hr : 0 < r j := by unfold r; positivity
  have hL := nativeLength_pos c j
  have he : ‖length c (r j) • k‖ = r j * frequency c k := by
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    simp only [length, frequency, mul_assoc]
  rw [he] at hk ⊢
  have hFreq : 0 ≤ frequency c k := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [activeWeight, scaledEdge, ite_eq_left hk, Real.sqrt_div hFreq,
    Real.sqrt_mul hr.le]
  have hs : 0 < Real.sqrt (r j) := Real.sqrt_pos.mpr hr
  calc
    _ = Real.sqrt (r j) * Real.sqrt (frequency c k) := by
      field_simp
      rw [Real.sq_sqrt hr.le, mul_comm (r j)]

/-- The weight on the physical removed leg cancels the radius of the
prepared coherent label and yields the original native energy read.
The equality is on the full retained band, with no lower frequency cut. -/
theorem physicalTrace_dualDilation_weighted_read (c : Constants) (s : Schedule) (j : ℕ)
    (v : CorrectionBand (s.band j)) :
    let L := length c (r j)
    let hL : 0 < L := nativeLength_pos c j
    let _f := (r j : ℂ) • dilate L (frameRep (v : RealFrameAmbient))
    let hf := amplitude_smul (r j : ℂ)
      (dilate_valid hL (faceOneBodyBand_valid v))
    weightedLabel (weight_measurable c s j) (fun k => (weight_bounds c s j k).2.2) hf =
      physicalTraceDualDilation (s.band j) hL
        (physicalTraceEnergyInclude (s.band j) ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict v)) := by
  intro L hL _f hf
  let w := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict v
  have he : frameRep (w : RealFrameAmbient) =ᵐ[volume] energyAmp (frameRep (v : RealFrameAmbient)) :=
    frameRep_ampLp (energy_valid v)
  have hD := dilate_congr_amp hL he
  have hSupport := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
    (band_support (show SignedFreeNativeBand (s.band j) from v))
  apply Lp.ext
  filter_upwards [weightedLabel_ae (weight_measurable c s j) (fun k => (weight_bounds c s j k).2.2) hf,
    physicalTrace_dualDilation_ae hL (physicalTraceEnergyInclude (s.band j) w),
    oneBody_fst_ae hD, oneBody_fst_ae hSupport] with p h₀ h₁ h₂ h₃
  rw [h₀, h₁]
  change _ = dilate L (frameRep (w : RealFrameAmbient)) (p.1 0) (p.2 0)
  rw [h₂]
  by_cases hk : ‖L • p.1 0‖ ≤ (s.band j)^2
  · have hWeight := congrArg (fun t : ℝ => (t : ℂ))
      (physicalTrace_activeWeight_on_band c s j (p.1 0) hk)
    push_cast at hWeight
    simp only [dilate, energyAmp, weightAmp, Pi.smul_apply, smul_eq_mul]
    linear_combination (L ^ (3 / 2 : ℝ) : ℝ) * frameRep (v : RealFrameAmbient) (L • p.1 0) (p.2 0) * hWeight
  · have hZero := h₃ (lt_of_not_ge hk)
    simp [dilate, energyAmp, weightAmp, hZero]

end QG.Scalar.Fields
