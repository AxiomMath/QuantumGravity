import QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleBand
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetCoordinates

/-! The actual native mesh and its upper-band complement on the one-particle removal space. -/

noncomputable section
open Filter MeasureTheory Set WithLp
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open PhysicalCorrectionLabelProduct
open ScalarModel.BH (Schedule units)
open NativeAntiWickCoherent (MeshSpace label label_vector)
open QG.Scalar.Laboratory (faceOneBodyBand faceAmpOfBand)

open private CorrectionBand physicalTrace_bandLabel from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleBand
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection
open private vector_valid pair_vector from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
open private energyAmp energy_valid from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private energyAmp_eq energy_coord_valid amplitude_of_ae_eq from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

set_option maxHeartbeats 1700000

variable {s : Schedule} {j : ℕ}

private def meshBandMode (S : Stage s j) (hb : 2 ≤ s.band j) (i : Fin S.modes.d) :
    CorrectionBand (s.band j) := by
  refine faceAmpOfBand _ (S.modes.valid i) (ae_of_all _ fun k hk => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hBand : 2 * s.band j ≤ (s.band j)^2 :=
    (mul_le_mul_of_nonneg_right hb (by linarith)).trans_eq (pow_two _).symm
  exact hk (le_trans (S.modesBand i h) hBand)

private def meshBandLinear (S : Stage s j) (hb : 2 ≤ s.band j) :
    MeshSpace S.modes →ₗ[ℂ] CorrectionBand (s.band j) where
  toFun z := ∑ i, z i • meshBandMode S hb i
  map_add' v w := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

private theorem meshBandLinear_apply (S : Stage s j) (hb : 2 ≤ s.band j) (z : MeshSpace S.modes) :
    (meshBandLinear S hb z : RealFrameAmbient) = ampLp (S.modes.vector z) := by
  change (∑ i, z i • meshBandMode S hb i : CorrectionBand (s.band j)).1 =
    ampLp (∑ i, z i • S.modes.b i)
  rw [ampLp_sum _ _ (fun i => amplitude_smul _ (S.modes.valid i))]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  exact Finset.sum_congr rfl fun i _ => (ampLp_smul _ (S.modes.valid i)).symm

private def meshBandIsometry (S : Stage s j) (hb : 2 ≤ s.band j) :
    MeshSpace S.modes →ₗᵢ[ℂ] CorrectionBand (s.band j) where
  toLinearMap := meshBandLinear S hb
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(meshBandLinear S hb z : RealFrameAmbient)‖ ^ 2 = ‖z‖ ^ 2
    rw [meshBandLinear_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ampLp_inner (vector_valid _ _) (vector_valid _ _), pair_vector _ (vector_valid _ _), label_vector]

private def meshBandSynthesis (S : Stage s j) (hb : 2 ≤ s.band j) :
    MeshSpace S.modes →L[ℂ] CorrectionBand (s.band j) :=
  (meshBandIsometry S hb).toContinuousLinearMap

private theorem meshBandSynthesis_adjoint (S : Stage s j) (hb : 2 ≤ s.band j)
    (v : CorrectionBand (s.band j)) :
    (meshBandSynthesis S hb).adjoint v = label S.modes (frameRep v) := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(meshBandLinear S hb z : RealFrameAmbient), (v : RealFrameAmbient)⟫_ℂ = _
  conv_lhs =>
    rw [meshBandLinear_apply, ← QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep v,
      ampLp_inner (vector_valid _ _) (QG.Scalar.Laboratory.faceOneBodyBand_valid v)]
  rw [← pair_conj, pair_vector _ (QG.Scalar.Laboratory.faceOneBodyBand_valid v), inner_conj_symm]

private def meshMatrix (S : Stage s j) : MeshSpace S.modes →L[ℂ] MeshSpace S.modes :=
  (Matrix.toEuclideanLin S.mesh).toContinuousLinearMap

private theorem meshMatrix_eq (S : Stage s j) (z : MeshSpace S.modes) :
    S.modes.vector (meshMatrix S z) = S.project (S.modes.vector z) := by
  change S.modes.vector (meshMatrix S z) = S.modes.vector
    (toLp 2 (S.mesh.mulVec (ofLp (label S.modes (S.modes.vector z)))))
  rw [label_vector]
  rfl

private theorem meshMatrix_norm (S : Stage s j) (hb : 2 ≤ s.band j) : ‖meshMatrix S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  have hRead (v : MeshSpace S.modes) : normAmp (S.modes.vector v) = ‖v‖ := by
    rw [← ampLp_norm (vector_valid _ _), ← meshBandLinear_apply S hb]
    exact (meshBandIsometry S hb).norm_map v
  rw [one_mul, ← hRead (meshMatrix S z), meshMatrix_eq, ← hRead z]
  exact S.normControl _ (vector_valid _ _)

/-- Synthesis with the original mesh matrix, before the energy read. -/
def physicalTraceMeshSynthesis (S : Stage s j) (hb : 2 ≤ s.band j) :
    MeshSpace S.modes →L[ℝ] OneParticleLabel :=
  (((physicalTraceOneParticleInclusion (s.band j)).comp (meshBandSynthesis S hb)).comp
    (meshMatrix S)).restrictScalars ℝ

/-- Orthogonal coordinate read of the original one-particle removal label. -/
def physicalTraceMeshCoordinates (S : Stage s j) (hb : 2 ≤ s.band j) :
    OneParticleLabel →L[ℝ] MeshSpace S.modes :=
  ((meshBandSynthesis S hb).adjoint.comp
    (physicalTraceOneParticleInclusion (s.band j)).adjoint).restrictScalars ℝ

private def upperLabelProject (b : ℝ) : OneParticleLabel →L[ℝ] OneParticleLabel :=
  ((physicalTraceOneParticleInclusion b).comp
    (physicalTraceOneParticleInclusion b).adjoint).restrictScalars ℝ

/-- The one-particle complement in the literal first-order correction. -/
def physicalTraceMeshComplement (S : Stage s j) (hb : 2 ≤ s.band j) :
    OneParticleLabel →L[ℝ] OneParticleLabel :=
  upperLabelProject (s.band j) - (physicalTraceMeshSynthesis S hb).comp
    (physicalTraceMeshCoordinates S hb)

private theorem product_le_one {x y : ℝ} (hx : x ≤ 1) (hy₀ : 0 ≤ y) (hy : y ≤ 1) :
    x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx hy₀).trans (by simpa only [one_mul] using hy)

theorem physicalTrace_meshComplement_norm (S : Stage s j) (hb : 2 ≤ s.band j) :
    ‖physicalTraceMeshComplement S hb‖ ≤ 2 := by
  let i := physicalTraceOneParticleInclusion (s.band j)
  have hi : ‖i‖ ≤ 1 := (physicalTrace_bandLabel _).norm_toContinuousLinearMap_le
  let B := meshBandSynthesis S hb
  have hB : ‖B‖ ≤ 1 := (meshBandIsometry S hb).norm_toContinuousLinearMap_le
  have hiA : ‖i.adjoint‖ ≤ 1 := ContinuousLinearMap.adjoint.norm_map i ▸ hi
  have hBA : ‖B.adjoint‖ ≤ 1 := ContinuousLinearMap.adjoint.norm_map B ▸ hB
  have hP : ‖upperLabelProject (s.band j)‖ ≤ 1 := by
    change ‖(i.comp i.adjoint).restrictScalars ℝ‖ ≤ 1
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (product_le_one hi (norm_nonneg _) hiA)
  have hS : ‖physicalTraceMeshSynthesis S hb‖ ≤ 1 := by
    change ‖((i.comp B).comp (meshMatrix S)).restrictScalars ℝ‖ ≤ 1
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (product_le_one ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (product_le_one hi (norm_nonneg _) hB)) (norm_nonneg _) (meshMatrix_norm S hb))
  have hC : ‖physicalTraceMeshCoordinates S hb‖ ≤ 1 := by
    change ‖(B.adjoint.comp i.adjoint).restrictScalars ℝ‖ ≤ 1
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (product_le_one hBA (norm_nonneg _) hiA)
  calc
    _ ≤ ‖upperLabelProject (s.band j)‖ + ‖(physicalTraceMeshSynthesis S hb).comp
          (physicalTraceMeshCoordinates S hb)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hP ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (product_le_one hS (norm_nonneg _) hC))
    _ = 2 := by norm_num

private theorem meshBandProject_apply (S : Stage s j) (hb : 2 ≤ s.band j)
    (v : CorrectionBand (s.band j)) :
    (meshBandSynthesis S hb (meshMatrix S ((meshBandSynthesis S hb).adjoint v)) :
      RealFrameAmbient) = ampLp (S.project (frameRep v)) := by
  change (meshBandLinear S hb (meshMatrix S ((meshBandSynthesis S hb).adjoint v)) :
      RealFrameAmbient) = _
  rw [meshBandLinear_apply, meshBandSynthesis_adjoint]
  rfl

private theorem energyRead_pair (S : Stage s j) (hb : 2 ≤ s.band j)
    (v : CorrectionBand (s.band j)) :
    signedFreeNativeEnergyRead (s.band j)
      (meshBandSynthesis (nativeRadialScalarStage S) hb
        (meshMatrix (nativeRadialScalarStage S)
          ((meshBandSynthesis (nativeRadialScalarStage S) hb).adjoint v))) =
    (physicalTrace_installedMeshEnergy S hb 0 ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict v) :
      RealFrameAmbient) := by
  let T := nativeRadialScalarStage S
  let a := DS.translate 0 (signedFreeNativeEnergyRep
    ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict v))
  let p := meshBandSynthesis T hb (meshMatrix T ((meshBandSynthesis T hb).adjoint v))
  have ha : a =ᵐ[volume] frameRep v := by
    simpa only [a, translate_zero_amp] using signedFreeNativeEnergyRep_read v
  have hp : T.project a = T.project (frameRep v) := by
    simp only [Stage.project, meshProject, realFrame_pair_congr EventuallyEq.rfl ha]
  have hTv : Amplitude (T.project (frameRep v)) :=
    vector_valid _ (meshMatrix T (label T.modes (frameRep v)))
  have hrep : frameRep (p : RealFrameAmbient) =ᵐ[volume] T.project (frameRep v) := by
    rw [show (p : RealFrameAmbient) = ampLp (T.project (frameRep v)) from meshBandProject_apply T hb v]
    exact frameRep_ampLp hTv
  have hEnergy : Amplitude (toEnergy units (T.project a)) := by
    rw [hp]
    apply amplitude_of_ae_eq (energy_valid p)
    rw [energyAmp_eq]
    filter_upwards [hrep] with k hk
    simp only [toEnergy, weightedAmp, hk]
  rw [physicalTrace_installedMeshEnergy_read, ← nativeRadialScalarStage_project S]
  change ampLp (energyAmp (frameRep (p : RealFrameAmbient))) = _
  apply ampLp_congr (energy_valid p) hEnergy
  rw [energyAmp_eq, hp]
  filter_upwards [hrep] with k hk
  simp only [toEnergy, weightedAmp, hk]

/-- With the native Gram matrix on synthesis and the orthogonal read on extraction,
the literal correction mesh and the one-particle map give the same energy label. -/
theorem physicalTrace_mesh_intertwines (S : Stage s j) (hb : 2 ≤ s.band j) :
    let h : 0 ≤ s.band j := by linarith
    let W := physicalTraceOneParticleEnergy (s.band j) h
    let T := nativeRadialScalarStage S
    W.comp ((physicalTraceMeshSynthesis T hb).comp (physicalTraceMeshCoordinates T hb)) =
      (physicalTrace_installedMeshEnergy S hb 0).comp W := by
  intro h W T
  ext1 u
  let i := physicalTraceOneParticleInclusion (s.band j)
  let v := i.adjoint u
  let p := meshBandSynthesis T hb (meshMatrix T ((meshBandSynthesis T hb).adjoint v))
  have hu : W u = (signedFreeNativeEnergyRead (s.band j)).rangeRestrict v := rfl
  change W (i p) = physicalTrace_installedMeshEnergy S hb 0 (W u)
  rw [physicalTrace_oneParticleEnergy_read, hu]
  exact Subtype.ext (energyRead_pair S hb v)

theorem physicalTrace_meshComplement_intertwines (S : Stage s j) (hb : 2 ≤ s.band j) :
    let h : 0 ≤ s.band j := by linarith
    let W := physicalTraceOneParticleEnergy (s.band j) h
    W.comp (physicalTraceMeshComplement (nativeRadialScalarStage S) hb) =
      (physicalTrace_translateNativeEnergy (s.band j) 0 -
        physicalTrace_installedMeshEnergy S hb 0).comp W := by
  intro h W
  have hP : W.comp (upperLabelProject (s.band j)) = W := by
    ext1 u
    let i := physicalTraceOneParticleInclusion (s.band j)
    change W (i (i.adjoint u)) = W u
    exact physicalTrace_oneParticleEnergy_read _ h _
  have hB : physicalTrace_translateNativeEnergy (s.band j) 0 =
      ContinuousLinearMap.id ℝ (SignedFreeNativeEnergy (s.band j)) := by
    ext1 z
    apply Subtype.ext
    change (physicalTrace_translateNativeEnergy (s.band j) 0 z : RealFrameAmbient) = z.1
    rw [physicalTrace_translateNativeEnergy_read, translate_zero_amp]
    exact (ampLp_congr (signedFreeNativeEnergyRep_energy_valid z) (energy_coord_valid z)
      (signedFreeNativeEnergyRep_energy z)).trans (frameRep_ext (frameRep_ampLp (energy_coord_valid z)))
  rw [physicalTraceMeshComplement, ContinuousLinearMap.comp_sub, hP, physicalTrace_mesh_intertwines,
    hB, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]


private theorem nativeMeshMatrix_injective (S : Stage s j) :
    Function.Injective (meshMatrix (nativeRadialScalarStage S)) := by
  classical
  let T := nativeRadialScalarStage S
  let v := Sum.elim (nativeRadialMeshWindows s j).mode
    (nativeRadialMeshTTMode (s := s) (j := j))
  let C : RadialMeshCoordinates v := nativeRadialMeshSpeciesCoordinates s j
  have hv (q : _) : Amplitude (v q) := by
    rcases q with q | q
    · exact nativeRadialMeshWindowMode_amplitude q
    · exact nativeRadialMeshTTMode_amplitude q
  apply (injective_iff_map_eq_zero (meshMatrix T)).mpr
  intro z hz
  let a := T.modes.vector z
  have ha : Amplitude a := vector_valid _ _
  have hproj : T.project a = 0 := by
    rw [← meshMatrix_eq T z, hz]
    simp [DS.Modes.vector]
  have hs : (∑ q, pairAmp (v q) a • v q) = 0 :=
    (radialMeshCoordinate_project_eq_rankOne C ha).symm.trans hproj
  have hSum : (∑ q, ‖pairAmp (v q) a‖ ^ 2) = 0 := by
    have he : pairAmp a (∑ q, pairAmp (v q) a • v q) = 0 := by rw [hs]; simp [pairAmp]
    rw [← ampLp_inner ha (amplitude_sum _ _ (fun q _ => amplitude_smul _ (hv q))),
      ampLp_sum _ _ (fun q => amplitude_smul _ (hv q)), inner_sum] at he
    simp only [ampLp_smul _ (hv _), inner_smul_right, ampLp_inner ha (hv _), ← pair_conj (v _) a,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
    exact_mod_cast he
  have hOrth (q : _) : pairAmp (v q) a = 0 := by
    have hN := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg ‖pairAmp (v q) a‖)).mp
      hSum q (Finset.mem_univ q)
    simpa only [pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero] using hN
  have hLabel : label T.modes a = 0 := by
    ext i
    change pairAmp (C.modes.b i) a = 0
    obtain ⟨d, hd⟩ := C.basisCombination i
    rw [hd, ← ampLp_inner (amplitude_sum _ _ (fun q _ => amplitude_smul _ (hv q))) ha,
      ampLp_sum _ _ (fun q => amplitude_smul _ (hv q)), sum_inner]
    simp only [ampLp_smul _ (hv _), inner_smul_left, ampLp_inner (hv _) ha, hOrth, mul_zero,
      Finset.sum_const_zero]
  rwa [label_vector] at hLabel

/-- The physical coherent plane retains every coordinate in its original
native Gram compression and in the subsequent energy read. -/
theorem physicalTrace_mesh_energy_injective (S : Stage s j) (hb : 2 ≤ s.band j) :
    let h : 0 ≤ s.band j := by linarith
    Function.Injective ((physicalTraceOneParticleEnergy (s.band j) h).comp
      (physicalTraceMeshSynthesis (nativeRadialScalarStage S) hb)) := by
  intro h
  let T := nativeRadialScalarStage S
  let B := meshBandSynthesis T hb
  let M := meshMatrix T
  have hEnergy : Function.Injective (signedFreeNativeEnergyRead (s.band j)).rangeRestrict := by
    intro u v he
    apply Subtype.ext
    have hm : signedFreeNativeEnergyRep ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict u)
        =ᵐ[volume] signedFreeNativeEnergyRep ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict v) := by
      rw [he]
    have hrep := (signedFreeNativeEnergyRep_read u).symm.trans
      (hm.trans (signedFreeNativeEnergyRep_read v))
    rw [← QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep u,
      ← QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep v]
    exact ampLp_congr (QG.Scalar.Laboratory.faceOneBodyBand_valid u)
      (QG.Scalar.Laboratory.faceOneBodyBand_valid v) hrep
  intro u v huv
  apply nativeMeshMatrix_injective S
  apply (meshBandIsometry T hb).injective
  apply hEnergy
  change physicalTraceOneParticleEnergy (s.band j) h
      (physicalTraceOneParticleInclusion (s.band j) (B (M u))) =
    physicalTraceOneParticleEnergy (s.band j) h
      (physicalTraceOneParticleInclusion (s.band j) (B (M v))) at huv
  change (signedFreeNativeEnergyRead (s.band j)).rangeRestrict (B (M u)) =
    (signedFreeNativeEnergyRead (s.band j)).rangeRestrict (B (M v))
  simpa only [physicalTrace_oneParticleEnergy_read] using huv

end QG.Scalar.Fields
