import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredDualMiddle
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceHighEnergyRead
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm

/-! The registered scalar and vector correction read at every translated high-band label. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open QG.Canonical.BH.FractionSymbol
open NativeAntiWickCoherent (label)
open PhysicalCorrectionWeightedLabel
open private nativeLength_pos from QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
open private weight_measurable weight_bounds from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedStage
open private amplitude_congr from QG.Scalar.Geometry.Spacetime.Restart
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private nativeTranslatedRep from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
open private CorrectionBand oneBody_fst_ae from QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleBand
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- Translating the input before the two native reads gives the registered
scalar and vector symbols on the literal translated laboratory amplitude. -/
theorem lineTranslated_jet {s : Schedule} {j : ℕ} (c : Constants) (S : Stage s j)
    (hb : 2 ≤ s.band j) (U : SignedFreeNativeEnergy (s.band j) → ℝ)
    (x : screenSpace) (y : Space3) :
    let z := signedFreeNativeHighEnergy (s.band j) x
    let f := DS.translate y (registeredTrace_highBand (s.band j) (frameRep x))
    let a := r j • dilate (length c (r j)) f
    let ha : Amplitude a := amplitude_smul (r j : ℂ) (dilate_valid (nativeLength_pos c j)
      (amplitude_translated ((amplitude_congr (signedFreeNativeHighBand_read (s.band j) x)).mp
        (faceOneBodyBand_valid (signedFreeNativeHighBand (s.band j) x))) y))
    let q := label (registeredAntiWickModes c j (nativeRadialScalarStage S).modes) a
    let w := weightedLabel (weight_measurable c s j) (fun k => (weight_bounds c s j k).2.2) ha
    regularEnergyCorrectionLocalJet U (physicalTrace_installedMeshEnergy S hb y)
      (physicalTrace_translateNativeEnergy (s.band j) y) z =
      physicalTraceRegisteredCorrectionScalar c S hb U q +
        2 * (⟪physicalTraceRegisteredCorrectionVector c S hb U q, w⟫_ℂ).re := by
  intro z f a ha q w
  let T := nativeRadialScalarStage S
  let z' := physicalTrace_translateNativeEnergy (s.band j) y z
  have hRep := nativeTranslatedRep y z
  obtain ⟨v₀, hv₀⟩ := (signedFreeNativeEnergyRead (s.band j)).surjective_rangeRestrict z'
  let v : CorrectionBand (s.band j) := v₀
  have hv : (signedFreeNativeEnergyRead (s.band j)).rangeRestrict v = z' := hv₀
  have hFrame : frameRep (v : RealFrameAmbient) =ᵐ[volume] f := by
    refine (signedFreeNativeEnergyRep_read v).symm.trans ?_
    rw [hv]
    refine hRep.trans ?_
    filter_upwards [signedFreeNativeHighEnergy_read (s.band j) x] with k hk
    simp only [f, DS.translate, z, hk]
  have hProj : physicalTrace_installedMeshEnergy S hb 0 z' =
      physicalTrace_installedMeshEnergy S hb y z := by
    have hLabel := physicalTrace_translate_projected_congr T 0 hRep
    simp only [translate_zero_amp] at hLabel
    have hProject : T.project (signedFreeNativeEnergyRep z') =
        T.project (DS.translate y (signedFreeNativeEnergyRep z)) :=
      congrArg (NativeAperture.amplitude T) ((nativeCollarEnergyCoordinates T).injective hLabel)
    apply Subtype.ext
    rw [physicalTrace_installedMeshEnergy_read, physicalTrace_installedMeshEnergy_read,
      translate_zero_amp, ← nativeRadialScalarStage_project S, hProject]
  have hZero : physicalTrace_translateNativeEnergy (s.band j) 0 z' = z' := by
    apply Subtype.ext
    rw [physicalTrace_translateNativeEnergy_read, translate_zero_amp]
    exact frameRep_ext ((frameRep_ampLp (signedFreeNativeEnergyRep_energy_valid z')).trans
      (signedFreeNativeEnergyRep_energy z'))
  let av := (r j : ℂ) • dilate (length c (r j)) (frameRep (v : RealFrameAmbient))
  have hav : Amplitude av := amplitude_smul (r j : ℂ)
    (dilate_valid (nativeLength_pos c j) (faceOneBodyBand_valid v))
  have hAmp : av =ᵐ[volume] a :=
    (dilate_congr_amp (nativeLength_pos c j) hFrame).const_smul (r j : ℂ)
  let qv := label (registeredAntiWickModes c j T.modes) av
  have hq : qv = q := by
    ext i : 1
    exact realFrame_pair_congr EventuallyEq.rfl hAmp
  let hw := weight_measurable c s j
  let hBound := fun k => (weight_bounds c s j k).2.2
  have hwEq : weightedLabel hw hBound hav = w := by
    change weightedLabel hw hBound hav = weightedLabel hw hBound ha
    apply Lp.ext
    filter_upwards [weightedLabel_ae hw hBound hav, weightedLabel_ae hw hBound ha,
      oneBody_fst_ae hAmp] with p hpv hp hpa
    rw [hpv, hp, hpa]
  have hRead := physicalTrace_registeredCorrection_read c S hb U v
  change regularEnergyCorrectionLocalJet U (physicalTrace_installedMeshEnergy S hb 0)
    (physicalTrace_translateNativeEnergy (s.band j) 0)
    (physicalTraceOneParticleEnergy (s.band j) (by linarith) (physicalTraceOneParticleInclusion _ v)) =
      physicalTraceRegisteredCorrectionScalar c S hb U qv +
        2 * (⟪physicalTraceRegisteredCorrectionVector c S hb U qv,
          weightedLabel hw hBound hav⟫_ℂ).re at hRead
  rw [physicalTrace_oneParticleEnergy_read, hv, hq, hwEq] at hRead
  simp only [regularEnergyCorrectionLocalJet, sub_apply] at hRead ⊢
  rw [hProj, hZero] at hRead
  exact hRead

end QG.Scalar.Integration.RegisteredClockBlocks
