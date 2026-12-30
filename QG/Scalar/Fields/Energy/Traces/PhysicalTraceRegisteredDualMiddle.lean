import QG.Scalar.Fields.Energy.Traces.PhysicalTraceDualContinuity

/-! The registered correction symbols in the actual laboratory coherent mesh. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Integration
open ScalarModel.BH (Schedule length r)
open NativeAntiWickCoherent (MeshSpace label)
open PhysicalCorrectionLabelProduct PhysicalCorrectionWeightedLabel PhysicalCorrectionVectorCoherent
open private CorrectionBand from QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleBand
open private physicalDualDilation from QG.Scalar.Fields.Energy.Traces.PhysicalTraceDualDilation
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private correctionLabel_real_inner from QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionLocalSymbol
open private nativeLength_pos nativeAntiWickScale registeredAntiWickModes_label from
  QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
open private weight_measurable weight_bounds from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedStage

set_option maxHeartbeats 2100000

variable {s : Schedule} {j : ℕ}

private def nativeCorrectionRead (S : Stage s j) (hb : 2 ≤ s.band j) :
    MeshSpace (nativeRadialScalarStage S).modes →L[ℝ] SignedFreeNativeEnergy (s.band j) :=
  (physicalTraceOneParticleEnergy (s.band j) (by linarith)).comp
    (physicalTraceMeshSynthesis (nativeRadialScalarStage S) hb)

private theorem nativeCorrectionRead_compact (S : Stage s j) (hb : 2 ≤ s.band j) (R : ℝ) :
    IsCompact (nativeCorrectionRead S hb ⁻¹' closedBall 0 R) := by
  let L := nativeCorrectionRead S hb
  have hInj : Function.Injective L := physicalTrace_mesh_energy_injective S hb
  obtain ⟨k, _, hk⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hInj
  refine (isCompact_closedBall 0 ((k : ℝ) * R)).of_isClosed_subset
    (isClosed_closedBall.preimage L.continuous) ?_
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖z‖ ≤ k * ‖L z‖ := by
      change ‖z‖ ≤ k * ‖L.toLinearMap z‖
      simpa only [dist_zero_right, map_zero] using hk.le_mul_dist z 0
    _ ≤ k * R := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) k.coe_nonneg

/-- Scalar part of the physical correction. The coherent coordinate divided
by the dyad radius uses the same Gram matrix as the native fitted column. -/
def physicalTraceRegisteredCorrectionScalar (c : Constants) (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) :
    MeshSpace (registeredAntiWickModes c j (nativeRadialScalarStage S).modes) → ℝ :=
  fun q => U (nativeCorrectionRead S hb ((r j)⁻¹ • q))

/-- The vector symbol lies in the dilated energy dual. The matching removed
leg carries the square-root frequency, including arbitrarily soft modes. -/
def physicalTraceRegisteredCorrectionVector (c : Constants) (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) :
    MeshSpace (registeredAntiWickModes c j (nativeRadialScalarStage S).modes) → OneParticleLabel :=
  fun q => physicalTraceDualDilation (s.band j) (nativeLength_pos c j)
    (physicalTraceNativeDualSymbol S hb U (nativeCorrectionRead S hb ((r j)⁻¹ • q)))

theorem physicalTrace_registeredCorrection_support (c : Constants) (S : Stage s j)
    (hb : 2 ≤ s.band j) (U : SignedFreeNativeEnergy (s.band j) → ℝ)
    (hU : ContDiff ℝ 1 U) (R : ℝ) (hOutside : ∀ z, R < ‖z‖ → U z = 0) :
    Continuous (physicalTraceRegisteredCorrectionScalar c S hb U) ∧
    HasCompactSupport (physicalTraceRegisteredCorrectionScalar c S hb U) ∧
    Continuous (physicalTraceRegisteredCorrectionVector c S hb U) ∧
    HasCompactSupport (physicalTraceRegisteredCorrectionVector c S hb U) := by
  let P := (nativeRadialScalarStage S).modes
  let e := nativeAntiWickScale P j
  let L := nativeCorrectionRead S hb
  let K := L ⁻¹' closedBall 0 R
  have hK : IsCompact K := nativeCorrectionRead_compact S hb R
  have hKC : IsCompact (e ⁻¹' K) := e.isCompact_preimage.mpr hK
  have hCont := L.continuous.comp e.continuous
  refine ⟨hU.continuous.comp hCont, HasCompactSupport.intro hKC ?_,
    (physicalTraceDualDilation _ _).continuous.comp
      ((physicalTrace_nativeDualSymbol_continuous S hb U hU).comp hCont),
    HasCompactSupport.intro hKC ?_⟩
  · intro q hq
    exact hOutside _ (lt_of_not_ge fun h => hq (mem_closedBall_zero_iff.mpr h))
  · intro q hq
    have hq' : R < ‖L (e q)‖ := lt_of_not_ge fun h => hq (mem_closedBall_zero_iff.mpr h)
    have hZero : U =ᶠ[𝓝 (L (e q))] (0 : SignedFreeNativeEnergy (s.band j) → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hq'] with z hz
      exact hOutside z hz
    have hd : fderiv ℝ U (L (e q)) = 0 := by rw [hZero.fderiv_eq]; simp
    change physicalTraceDualDilation (s.band j) (nativeLength_pos c j)
      (physicalTraceNativeDualSymbol S hb U (L (e q))) = 0
    rw [physicalTrace_nativeDualSymbol_of_fderiv_zero S hb U _ hd, map_zero]

theorem physicalTrace_registeredCorrection_vector_norm (c : Constants) (S : Stage s j)
    (hb : 2 ≤ s.band j) (U : SignedFreeNativeEnergy (s.band j) → ℝ)
    (q : MeshSpace (registeredAntiWickModes c j (nativeRadialScalarStage S).modes)) :
    ‖physicalTraceRegisteredCorrectionVector c S hb U q‖ ≤
      (3 / 2 : ℝ) * ‖fderiv ℝ U (nativeCorrectionRead S hb ((r j)⁻¹ • q))‖ := by
  change ‖physicalDualDilation (s.band j) (nativeLength_pos c j)
    (physicalTraceNativeDualSymbol S hb U (nativeCorrectionRead S hb ((r j)⁻¹ • q)))‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact physicalTrace_nativeDualSymbol_norm S hb U _

/-- The scalar and vector installed laboratory symbols recover the full
native local jet, including incident directions outside the coherent plane. -/
theorem physicalTrace_registeredCorrection_read (c : Constants) (S : Stage s j)
    (hb : 2 ≤ s.band j) (U : SignedFreeNativeEnergy (s.band j) → ℝ)
    (v : CorrectionBand (s.band j)) :
    let T := nativeRadialScalarStage S
    let z := frameRep (v : RealFrameAmbient)
    let W := physicalTraceOneParticleEnergy (s.band j) (by linarith)
    let p := physicalTraceOneParticleInclusion (s.band j) v
    let L := length c (r j)
    let a := r j • dilate L z
    let ha : Amplitude a := amplitude_smul (r j : ℂ)
      (dilate_valid (nativeLength_pos c j) (QG.Scalar.Laboratory.faceOneBodyBand_valid v))
    let q := label (registeredAntiWickModes c j T.modes) a
    let w := weightedLabel (weight_measurable c s j) (fun k => (weight_bounds c s j k).2.2) ha
    regularEnergyCorrectionLocalJet U
      (physicalTrace_installedMeshEnergy S hb 0) (physicalTrace_translateNativeEnergy (s.band j) 0)
      (W p) =
      physicalTraceRegisteredCorrectionScalar c S hb U q +
        2 * (⟪physicalTraceRegisteredCorrectionVector c S hb U q, w⟫_ℂ).re := by
  intro T z W p L a ha q w
  have hq : (r j)⁻¹ • q = physicalTraceMeshCoordinates T hb p :=
    (registeredAntiWickModes_label j T.modes z).trans (physicalTrace_meshCoordinates_read T hb v).symm
  have hw : w = physicalTraceDualDilation _ (nativeLength_pos c j)
      (physicalTraceEnergyInclude _ (W p)) := by
    rw [show W p = (signedFreeNativeEnergyRead (s.band j)).rangeRestrict v from
      physicalTrace_oneParticleEnergy_read _ _ v]
    exact physicalTrace_dualDilation_weighted_read c s j v
  rw [physicalTrace_nativeDualSymbol_localJet S hb U p]
  unfold physicalTraceRegisteredCorrectionScalar physicalTraceRegisteredCorrectionVector
  rw [hq, hw, ← correctionLabel_real_inner]
  exact congrArg (fun t : ℝ => U (nativeCorrectionRead S hb (physicalTraceMeshCoordinates T hb p)) + 2 * t)
    ((physicalDualDilation _ (nativeLength_pos c j)).inner_map_map _ _).symm

end QG.Scalar.Fields
