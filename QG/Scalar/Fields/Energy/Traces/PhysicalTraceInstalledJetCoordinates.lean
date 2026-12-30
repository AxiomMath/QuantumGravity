import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeStage
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffLegs
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshInstalledHigherMoment
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshPlateau

/-! Coordinate maps for the installed mesh transfer in Volume I. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace NNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativeAperture NativeMeshInputSymbol NativeAntiWickCoherent
open ScalarModel.BH (Schedule units r)
open QG.Scalar.Laboratory (faceAmpOfBand)
open Dirichlet (xNorm_zero_eq_normAmp)
open private nativeCollar_weighted_amplitude nativeCollar_xWeight_zero nativeCollar_amplitude_band
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private energyAmp energy_valid from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private energyAmp_eq from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
open private weighted_valid from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
open private physicalTrace_highBand_toEnergy physicalTrace_toEnergy_sub
  from QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementFitted
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private nativeRep_support from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffLegs
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open QG.Scalar.Barriers (hasDerivAt_cis norm_cis)
open private amplitude_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {s : Schedule} {j : ℕ}

private theorem energy_read_amp (b : ℝ) (f : Amp) (hf : Amplitude f)
    (hBand : ∀ᵐ k ∂volume, k ∉ {k : Space3 | ‖k‖ ≤ b ^ 2} → f k = 0)
    (he : Amplitude (toEnergy units f)) :
    signedFreeNativeEnergyRead b ⟨ampLp f, (faceAmpOfBand f hf hBand).2⟩ = ampLp (toEnergy units f) := by
  let w : SignedFreeNativeBand b := ⟨ampLp f, (faceAmpOfBand f hf hBand).2⟩
  change ampLp (energyAmp (frameRep w)) = _
  refine ampLp_congr (energy_valid w) he ?_
  filter_upwards [frameRep_ampLp hf] with k hk
  change frameRep (w : RealFrameAmbient) k = f k at hk
  simp only [energyAmp_eq, toEnergy, weightedAmp, hk]

private def meshEnergySynthesis (S : Stage s j) : NativeCollarEnergySpace S →L[ℝ] RealFrameAmbient :=
  let L : NativeCollarEnergySpace S →ₗ[ℝ] RealFrameAmbient :=
    ((nativeCollarEnergyMap S).restrictScalars ℝ).comp (nativeCollarDecode S).toLinearMap
  L.mkContinuous 1 fun z => by
    change ‖nativeCollarEnergyMap S (nativeCollarDecode S z)‖ ≤ 1 * ‖z‖
    rw [nativeCollarEnergyMap_norm, one_mul, ← nativeCollarEnergyCoordinates_norm,
      show nativeCollarEnergyCoordinates S (nativeCollarDecode S z) = z from
        (nativeCollarEnergyCoordinates S).apply_symm_apply z]

private theorem meshEnergySynthesis_range (S : Stage s j) (hb : 2 ≤ s.band j) (z : NativeCollarEnergySpace S) :
    meshEnergySynthesis S z ∈ LinearMap.range (signedFreeNativeEnergyRead (s.band j)) := by
  let p := nativeCollarDecode S z
  let f := amplitude S p
  have hb' : 2 * s.band j ≤ (s.band j) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ s.band j by linarith) (show 0 ≤ s.band j - 2 by linarith)]
  have hSup : ∀ᵐ k ∂volume, k ∉ {k : Space3 | ‖k‖ ≤ (s.band j) ^ 2} → f k = 0 :=
    ae_of_all _ fun k hk => nativeCollar_amplitude_band S p k (hb'.trans_lt (lt_of_not_ge hk))
  exact ⟨_, energy_read_amp _ f (amplitude_valid S p) hSup (nativeCollar_weighted_amplitude S p)⟩

private def meshEnergyLift (S : Stage s j) (hb : 2 ≤ s.band j) :
    NativeCollarEnergySpace S →L[ℝ] SignedFreeNativeEnergy (s.band j) :=
  (meshEnergySynthesis S).codRestrict _ (meshEnergySynthesis_range S hb)

private theorem meshEnergyLift_norm (S : Stage s j) (hb : 2 ≤ s.band j) (z : NativeCollarEnergySpace S) :
    ‖meshEnergyLift S hb z‖ = ‖z‖ := by
  change ‖nativeCollarEnergyMap S (nativeCollarDecode S z)‖ = _
  rw [nativeCollarEnergyMap_norm, ← nativeCollarEnergyCoordinates_norm,
    show nativeCollarEnergyCoordinates S (nativeCollarDecode S z) = z from
      (nativeCollarEnergyCoordinates S).apply_symm_apply z]

/-- Read the actual projected translated label and synthesize it in the
same full native energy chart as the uncompressed high-band input. -/
def physicalTrace_installedMeshEnergy (S₀ : Stage s j) (hb : 2 ≤ s.band j) (y : Space3) :
    SignedFreeNativeEnergy (s.band j) →L[ℝ] SignedFreeNativeEnergy (s.band j) :=
  let S := nativeRadialScalarStage S₀
  (meshEnergyLift S hb).comp (physicalTrace_energyMap signedFreeNativeEnergyRep
    signedFreeNativeEnergyRep_energy_valid (fun z => (signedFreeNativeEnergyRep_norm z).le)
    signedFreeNativeEnergyRep_add signedFreeNativeEnergyRep_smul S y)

theorem physicalTrace_installedMeshEnergy_continuous (S₀ : Stage s j) (hb : 2 ≤ s.band j) :
    Continuous (physicalTrace_installedMeshEnergy S₀ hb) :=
  continuous_const.clm_comp (physicalTrace_energyMap_continuous _ _ _ _ _ _ rfl)

theorem physicalTrace_installedMeshEnergy_norm (S₀ : Stage s j) (hb : 2 ≤ s.band j) (y : Space3) :
    ‖physicalTrace_installedMeshEnergy S₀ hb y‖ ≤ 2 := by
  apply opNorm_le_bound _ (by norm_num)
  intro z
  rw [physicalTrace_installedMeshEnergy, comp_apply, meshEnergyLift_norm]
  exact le_of_opNorm_le _ (physicalTrace_energyMap_norm_le _ _ _ _ _ _ rfl
    (nativeRadialScalarStage_project S₀) signedFreeNativeEnergyRep_valid y) z

theorem physicalTrace_installedMeshEnergy_read (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (y : Space3) (z : SignedFreeNativeEnergy (s.band j)) :
    (physicalTrace_installedMeshEnergy S₀ hb y z : RealFrameAmbient) =
      ampLp (toEnergy units (nativeRadialPhysicalProject s j (DS.translate y (signedFreeNativeEnergyRep z)))) := by
  rw [physicalTrace_installedMeshEnergy, comp_apply, physicalTrace_energyMap_apply _ _ _ _ _ _ rfl]
  let S := nativeRadialScalarStage S₀
  let w := DS.translate y (signedFreeNativeEnergyRep z)
  have h : nativeCollarDecode S (nativeCollarProjectedLabel S w) = projectCoefficients S (label S.modes w) :=
    (nativeCollarEnergyCoordinates S).symm_apply_apply _
  change ampLp (toEnergy units (amplitude S (nativeCollarDecode S (nativeCollarProjectedLabel S w)))) = _
  rw [h, ← nativeRadialScalarStage_project S₀]
  rfl

private theorem translated_rep_energy_valid {b : ℝ} (y : Space3) (z : SignedFreeNativeEnergy b) :
    Amplitude (toEnergy units (DS.translate y (signedFreeNativeEnergyRep z))) := by
  rw [energy_translate]
  exact amplitude_translated (signedFreeNativeEnergyRep_energy_valid z) y

private def translatedEnergyEmbedding (b : ℝ) (y : Space3) :
    SignedFreeNativeEnergy b →L[ℝ] RealFrameAmbient := by
  refine physicalTrace_energyEmbedding (fun z => DS.translate y (signedFreeNativeEnergyRep z))
    (translated_rep_energy_valid y) (fun z => ?_) (fun u v => ?_) (fun a u => ?_)
  · rw [energy_translate, normAmp_translate_exact, signedFreeNativeEnergyRep_norm]
  · filter_upwards [signedFreeNativeEnergyRep_add u v] with k hk
    simp only [DS.translate, hk, Pi.add_apply, smul_add]
  · filter_upwards [signedFreeNativeEnergyRep_smul a u] with k hk
    simp only [DS.translate, hk, Pi.smul_apply]
    exact smul_comm _ _ _

/-- The translated high-band reference on the full deterministic energy chart. -/
def physicalTrace_translateNativeEnergy (b : ℝ) (y : Space3) :
    SignedFreeNativeEnergy b →L[ℝ] SignedFreeNativeEnergy b :=
  (translatedEnergyEmbedding b y).codRestrict _ fun z => by
    let f := DS.translate y (signedFreeNativeEnergyRep z)
    have hf := amplitude_translated (signedFreeNativeEnergyRep_valid z) y
    have hS : ∀ᵐ k ∂volume, k ∉ {k : Space3 | ‖k‖ ≤ b ^ 2} → f k = 0 := by
      filter_upwards [nativeRep_support z] with k hk hh
      simp only [f, DS.translate, hk (lt_of_not_ge hh), smul_zero]
    exact ⟨_, energy_read_amp b f hf hS (translated_rep_energy_valid y z)⟩

theorem physicalTrace_translateNativeEnergy_read (b : ℝ) (y : Space3) (z : SignedFreeNativeEnergy b) :
    (physicalTrace_translateNativeEnergy b y z : RealFrameAmbient) =
      ampLp (toEnergy units (DS.translate y (signedFreeNativeEnergyRep z))) := rfl

theorem physicalTrace_translateNativeEnergy_norm (b : ℝ) (y : Space3) :
    ‖physicalTrace_translateNativeEnergy b y‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro z
  change ‖(physicalTrace_translateNativeEnergy b y z : RealFrameAmbient)‖ ≤ _
  rw [physicalTrace_translateNativeEnergy_read, ampLp_norm (translated_rep_energy_valid y z),
    energy_translate, normAmp_translate_exact, signedFreeNativeEnergyRep_norm, one_mul]

private theorem trace_cis_sub_le (s t : ℝ) : ‖cis s - cis t‖ ≤ |s - t| := by
  have hd (x : ℝ) : ‖deriv cis x‖ ≤ 1 := by
    have h : HasDerivAt cis (Complex.I * cis x) x := by
      simpa only [one_mul, Complex.ofReal_one, mul_one] using hasDerivAt_cis 1 x
    rw [h.deriv, norm_mul, Complex.norm_I, norm_cis, mul_one]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := cis) (fun x _ => by simpa using (hasDerivAt_cis 1 x).differentiableAt)
    (fun x _ => hd x) (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem trace_normAmp_component_ae {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ᵐ k ∂volume, ∀ i, ‖f k i‖ ≤ ‖g k i‖) : normAmp f ≤ normAmp g := by
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re,
    ← integral_re (amplitude_integrable hf hf), ← integral_re (amplitude_integrable hg hg)]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (amplitude_integrable hf hf).re (amplitude_integrable hg hg).re
  filter_upwards [h] with k hk
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_comm (conj _) _, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hk i) 2

theorem physicalTrace_translateNativeEnergy_continuous (b : ℝ) :
    Continuous (physicalTrace_translateNativeEnergy b) := by
  have h (u v : Space3) : ‖physicalTrace_translateNativeEnergy b u - physicalTrace_translateNativeEnergy b v‖ ≤
      b ^ 2 * ‖u - v‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro z
    let f := toEnergy units (signedFreeNativeEnergyRep z)
    have hf := signedFreeNativeEnergyRep_energy_valid z
    have hu := amplitude_translated hf u
    have hv := amplitude_translated hf v
    change ‖(physicalTrace_translateNativeEnergy b u z : RealFrameAmbient) -
      (physicalTrace_translateNativeEnergy b v z : RealFrameAmbient)‖ ≤ _
    rw [physicalTrace_translateNativeEnergy_read, physicalTrace_translateNativeEnergy_read,
      energy_translate, energy_translate, ← ampLp_sub hu hv, ampLp_norm (amplitude_sub hu hv)]
    let c := b ^ 2 * ‖u - v‖
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    let g : Amp := (c : ℂ) • f
    have hg := amplitude_smul (c : ℂ) hf
    have hEq : normAmp g = c * ‖z‖ := by
      change normAmp ((c : ℂ) • f) = _
      rw [← ampLp_norm hg, ampLp_smul c hf, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc, ampLp_norm hf, signedFreeNativeEnergyRep_norm]
    refine ((trace_normAmp_component_ae (amplitude_sub hu hv) hg) ?_).trans_eq hEq
    filter_upwards [nativeRep_support z] with k hSupport
    intro i
    change ‖cis (-⟪k, u⟫_ℝ) * f k i - cis (-⟪k, v⟫_ℝ) * f k i‖ ≤
      ‖(c : ℂ) * f k i‖
    rw [← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    by_cases hk : ‖k‖ ≤ b ^ 2
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (trace_cis_sub_le _ _).trans ?_
      have he : -⟪k, u⟫_ℝ - -⟪k, v⟫_ℝ = -⟪k, u - v⟫_ℝ := by rw [inner_sub_right]; ring
      rw [he, abs_neg]
      exact (abs_real_inner_le_norm k (u - v)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    · have hzero : f k = 0 := by simp [f, toEnergy, weightedAmp, hSupport (lt_of_not_ge hk)]
      simp [hzero]
  have hLip : LipschitzWith (⟨b ^ 2, sq_nonneg b⟩ : ℝ≥0) (physicalTrace_translateNativeEnergy b) :=
    lipschitzWith_iff_norm_sub_le.mpr h
  exact hLip.continuous

end QG.Scalar.Fields
