import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionWeightedLabel
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! The native energy read on the original momentum and spin space
of the complementary one-particle correction. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 1500000

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Scalar.Laboratory
open QG.Scalar.Geometry.PhysicalCorrectionLabelProduct
open private amplitudeLabel amplitudeLabel_ae amplitudeLabel_norm
  from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionWeightedLabel
open private band_valid band_support energyAmp energy_valid
  from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private normAmp_weighted_le weighted_amp_of_bound
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

private abbrev CorrectionBand (b : ℝ) := faceOneBodyBand {k : Space3 | ‖k‖ ≤ b^2}

private theorem oneBody_fst_ae {P : Space3 → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ p ∂dm 1, P (p.1 0) :=
  Measure.quasiMeasurePreserving_fst.ae
    ((volume_preserving_funUnique (Fin 1) Space3).quasiMeasurePreserving.ae h)

private def physicalTrace_bandLabel (b : ℝ) : CorrectionBand b →ₗᵢ[ℂ] OneParticleLabel where
  toFun v := amplitudeLabel (faceOneBodyBand_valid v)
  map_add' v w := by
    apply Lp.ext
    filter_upwards [amplitudeLabel_ae (faceOneBodyBand_valid (v+w)),
      amplitudeLabel_ae (faceOneBodyBand_valid v), amplitudeLabel_ae (faceOneBodyBand_valid w),
      Lp.coeFn_add (amplitudeLabel (faceOneBodyBand_valid v))
        (amplitudeLabel (faceOneBodyBand_valid w)),
      oneBody_fst_ae (frameRep_add (v : RealFrameAmbient) w)] with p h₀ h₁ h₂ h₃ h₄
    rw [h₀, h₃]
    change frameRep ((v : RealFrameAmbient) + w) (p.1 0) (p.2 0) =
      (amplitudeLabel (faceOneBodyBand_valid v) : Modes 1 → ℂ) p +
      (amplitudeLabel (faceOneBodyBand_valid w) : Modes 1 → ℂ) p
    rw [h₄, h₁, h₂, Pi.add_apply]
    rfl
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [amplitudeLabel_ae (faceOneBodyBand_valid (a • v)),
      amplitudeLabel_ae (faceOneBodyBand_valid v),
      Lp.coeFn_smul a (amplitudeLabel (faceOneBodyBand_valid v)),
      oneBody_fst_ae (frameRep_smul a (v : RealFrameAmbient))] with p h₀ h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₀, h₂]
    change frameRep (a • (v : RealFrameAmbient)) (p.1 0) (p.2 0) =
      a • (amplitudeLabel (faceOneBodyBand_valid v) : Modes 1 → ℂ) p
    rw [h₃, h₁, Pi.smul_apply]
    rfl
  norm_map' v := by
    change ‖amplitudeLabel (faceOneBodyBand_valid v)‖ = ‖(v : RealFrameAmbient)‖
    rw [amplitudeLabel_norm, ← ampLp_norm (faceOneBodyBand_valid v), ampLp_faceOneBodyBand_rep]

private def physicalTrace_bandEnergy (b : ℝ) (hb : 0 ≤ b) :
    SignedFreeNativeBand b →L[ℝ] SignedFreeNativeEnergy b :=
  (signedFreeNativeEnergyRead b).rangeRestrict.mkContinuous b fun v => by
    rw [show ‖(signedFreeNativeEnergyRead b).rangeRestrict v‖ =
      ‖signedFreeNativeEnergyRead b v‖ from rfl, signedFreeNativeEnergyRead_norm]
    let w : Space3 → ℝ := fun k => min (Real.sqrt ‖k‖) b
    have hw : Measurable w := by dsimp [w]; fun_prop
    have hB (k : Space3) : |w k| ≤ b := by
      rw [abs_of_nonneg (le_min (Real.sqrt_nonneg _) hb)]
      exact min_le_right _ _
    have hSame : energyAmp (frameRep v) =ᵐ[volume] weightedAmp (frameRep v) w := by
      filter_upwards [band_support v] with k hk
      by_cases h : ‖k‖ ≤ b^2
      · have hsqrt := (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hb)
        simp [w, min_eq_left hsqrt, energyAmp, weightAmp, weightedAmp]
      · simp [energyAmp, weightAmp, weightedAmp, hk (lt_of_not_ge h)]
    have hNorm : normAmp (energyAmp (frameRep v)) = normAmp (weightedAmp (frameRep v) w) := by
      have hvalid := weighted_amp_of_bound (band_valid v) hw hb hB
      rw [← ampLp_norm (energy_valid v), ← ampLp_norm hvalid,
        ampLp_congr (energy_valid v) hvalid hSame]
    change normAmp (energyAmp (frameRep v)) ≤ _
    rw [hNorm]
    exact (normAmp_weighted_le (band_valid v) hw hb hB).trans_eq (by
      rw [← ampLp_norm (band_valid v)]
      congr 1
      exact congrArg (fun u : RealFrameAmbient => ‖u‖)
        (ampLp_faceOneBodyBand_rep (⟨v, v.2⟩ : CorrectionBand b)))

private theorem physicalTrace_bandEnergy_norm (b : ℝ) (hb : 0 ≤ b) :
    ‖physicalTrace_bandEnergy b hb‖ ≤ b :=
  LinearMap.mkContinuous_norm_le _ hb _

/-- Isometric inclusion of the full screened upper band into the original
one-particle removal space, with the same Lebesgue and spin measures. -/
def physicalTraceOneParticleInclusion (b : ℝ) : CorrectionBand b →L[ℂ] OneParticleLabel :=
  (physicalTrace_bandLabel b).toContinuousLinearMap

/-- The adjoint first restricts to the screened upper band. The square-root
frequency weight then recovers the literal native energy coordinate. -/
def physicalTraceOneParticleEnergy (b : ℝ) (hb : 0 ≤ b) :
    OneParticleLabel →L[ℝ] SignedFreeNativeEnergy b :=
  (physicalTrace_bandEnergy b hb).comp ((physicalTraceOneParticleInclusion b).adjoint.restrictScalars ℝ)

theorem physicalTrace_oneParticleEnergy_norm (b : ℝ) (hb : 0 ≤ b) :
    ‖physicalTraceOneParticleEnergy b hb‖ ≤ b := by
  have hA : ‖physicalTraceOneParticleInclusion b‖ ≤ 1 :=
    (physicalTrace_bandLabel b).norm_toContinuousLinearMap_le
  have hB : ‖(physicalTraceOneParticleInclusion b).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hA
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  change ‖physicalTrace_bandEnergy b hb ((physicalTraceOneParticleInclusion b).adjoint v)‖ ≤ b * ‖v‖
  calc
    _ ≤ b * ‖(physicalTraceOneParticleInclusion b).adjoint v‖ :=
      (physicalTrace_bandEnergy b hb).le_of_opNorm_le (physicalTrace_bandEnergy_norm b hb) _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((physicalTraceOneParticleInclusion b).adjoint.le_of_opNorm_le hB v).trans_eq (one_mul _)) hb

theorem physicalTrace_oneParticleEnergy_read (b : ℝ) (hb : 0 ≤ b) (v : CorrectionBand b) :
    physicalTraceOneParticleEnergy b hb (physicalTraceOneParticleInclusion b v) =
      (signedFreeNativeEnergyRead b).rangeRestrict v := by
  have h := DFunLike.congr_fun (physicalTrace_bandLabel b).adjoint_comp_self v
  change (physicalTraceOneParticleInclusion b).adjoint (physicalTraceOneParticleInclusion b v) = v at h
  change (signedFreeNativeEnergyRead b).rangeRestrict
    ((physicalTraceOneParticleInclusion b).adjoint (physicalTraceOneParticleInclusion b v)) = _
  rw [h]

end QG.Scalar.Fields
