import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
import QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionEnergyTerms

/-! Ordinary and energy frequency legs of the two cutoffs in I (10.12), `sp:I:eq:physical-trace-correction`. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson
open ScalarModel.BH (units)
open QG.Scalar.Laboratory (faceAmpOfBand)
open private band_support energyAmp energy_valid from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private energyAmp_eq from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
open private weightAmp_of_ae_ball from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private second_deriv_eq from QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionEnergyTerms

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

private theorem nativeRep_support {b : ℝ} (z : SignedFreeNativeEnergy b) :
    ∀ᵐ k ∂volume, b ^ 2 < ‖k‖ → signedFreeNativeEnergyRep z k = 0 := by
  obtain ⟨x, rfl⟩ := (signedFreeNativeEnergyRead b).surjective_rangeRestrict z
  filter_upwards [band_support x, signedFreeNativeEnergyRep_read x] with k hk he
  rwa [he]

private theorem nativeCoord_support {b : ℝ} (z : SignedFreeNativeEnergy b) :
    ∀ᵐ k ∂volume, b ^ 2 < ‖k‖ → frameRep (z : RealFrameAmbient) k = 0 := by
  filter_upwards [nativeRep_support z, signedFreeNativeEnergyRep_energy z] with k hk he ht
  rw [← he, toEnergy, weightedAmp, hk ht, smul_zero]

private def nativeEnergyScreen (b : ℝ) : SignedFreeNativeEnergy b →L[ℝ] screenSpace :=
  (LinearMap.range (signedFreeNativeEnergyRead b)).subtypeL.codRestrict screenSpace fun z => by
    change ∀ᵐ k ∂volume, Screen k (frameRep (z : RealFrameAmbient) k)
    filter_upwards [(signedFreeNativeEnergyRep_energy_valid z).2,
      signedFreeNativeEnergyRep_energy z] with k hk he using he ▸ hk

section Weight

variable {b cap : ℝ} {w : Space3 → ℝ}
  (hw : Measurable w) (hc : 0 ≤ cap) (hpos : ∀ k, 0 ≤ w k)

private theorem minWeight_le (hc' : 0 ≤ cap) (hpos' : ∀ k, 0 ≤ w k) (k : Space3) :
    |min cap (w k)| ≤ cap :=
  (abs_of_nonneg (le_min hc' (hpos' k))).trans_le (min_le_left _ _)

private def nativeEnergyMultiplier : SignedFreeNativeEnergy b →L[ℝ] screenSpace :=
  (normalTraceWeight (measurable_const.min hw) hc (minWeight_le hc hpos)).comp
    (nativeEnergyScreen b)

private theorem nativeEnergyMultiplier_le (z : SignedFreeNativeEnergy b) :
    ‖nativeEnergyMultiplier hw hc hpos z‖ ≤ cap * ‖z‖ :=
  normalTrace_weight_bound (measurable_const.min hw) hc (minWeight_le hc hpos) (nativeEnergyScreen b z)

private theorem nativeEnergyMultiplier_rep
    (hband : ∀ k, ‖k‖ ≤ b ^ 2 → w k ≤ cap) (z : SignedFreeNativeEnergy b) :
    frameRep (nativeEnergyMultiplier hw hc hpos z) =ᵐ[volume]
      weightAmp w (frameRep (z : RealFrameAmbient)) := by
  refine (normalTrace_weight_rep (measurable_const.min hw) hc (minWeight_le hc hpos)
    (nativeEnergyScreen b z)).trans ?_
  filter_upwards [nativeCoord_support z] with k hk
  change weightAmp (fun k => min cap (w k)) (frameRep (z : RealFrameAmbient)) k = _
  by_cases ht : ‖k‖ ≤ b ^ 2
  · rw [weightAmp, weightAmp, min_eq_right (hband k ht)]
  · simp only [weightAmp, hk (lt_of_not_ge ht), smul_zero]

end Weight

/-- The amplitude-space value of the frequency multiplier on a native energy input. -/
def signedFreeNativeOmegaAmplitude {b : ℝ} (hb : 0 ≤ b) :
    SignedFreeNativeEnergy b →L[ℝ] screenSpace :=
  nativeEnergyMultiplier (Real.continuous_sqrt.measurable.comp measurable_norm) hb
    (fun k => Real.sqrt_nonneg ‖k‖)

theorem signedFreeNativeOmegaAmplitude_norm {b : ℝ} (hb : 0 ≤ b) :
    ‖signedFreeNativeOmegaAmplitude hb‖ ≤ b :=
  opNorm_le_bound _ hb
    (nativeEnergyMultiplier_le (Real.continuous_sqrt.measurable.comp measurable_norm) hb
      (fun k => Real.sqrt_nonneg ‖k‖))

theorem signedFreeNativeOmegaAmplitude_rep {b : ℝ} (hb : 0 ≤ b) (z : SignedFreeNativeEnergy b) :
    frameRep (signedFreeNativeOmegaAmplitude hb z) =ᵐ[volume]
      weightAmp (fun k => ‖k‖) (signedFreeNativeEnergyRep z) := by
  refine (nativeEnergyMultiplier_rep (Real.continuous_sqrt.measurable.comp measurable_norm) hb
    (fun k => Real.sqrt_nonneg ‖k‖) (fun k hk => ?_) z).trans ?_
  · exact (Real.sqrt_le_sqrt hk).trans_eq (Real.sqrt_sq hb)
  filter_upwards [signedFreeNativeEnergyRep_energy z] with k hk
  funext i
  rw [weightAmp, weightAmp, ← hk]
  simp only [toEnergy, weightedAmp, units, one_mul, Function.comp_apply, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg k)]

theorem signedFreeNativeOmegaAmplitude_norm_eq {b : ℝ} (hb : 0 ≤ b) (z : SignedFreeNativeEnergy b) :
    ‖signedFreeNativeOmegaAmplitude hb z‖ =
      normAmp (weightAmp (fun k => ‖k‖) (signedFreeNativeEnergyRep z)) := by
  let w := signedFreeNativeOmegaAmplitude hb z
  have he := signedFreeNativeOmegaAmplitude_rep hb z
  calc
    ‖w‖ = normAmp (frameRep w) :=
      (congrArg norm (screen_rep w)).symm.trans (ampLp_norm (screen_valid w))
    _ = _ := by rw [normAmp, normAmp, realFrame_pair_congr he he]

private def nativeOmegaCoord (b : ℝ) : SignedFreeNativeEnergy b →L[ℝ] screenSpace :=
  nativeEnergyMultiplier measurable_norm (sq_nonneg b) norm_nonneg

private theorem nativeOmegaCoord_rep {b : ℝ} (z : SignedFreeNativeEnergy b) :
    frameRep (nativeOmegaCoord b z) =ᵐ[volume]
      weightAmp (fun k => ‖k‖) (frameRep (z : RealFrameAmbient)) :=
  nativeEnergyMultiplier_rep measurable_norm (sq_nonneg b) norm_nonneg (fun _ hk => hk) z

private theorem nativeOmegaCoord_range {b : ℝ} (z : SignedFreeNativeEnergy b) :
    (nativeOmegaCoord b z : RealFrameAmbient) ∈ LinearMap.range (signedFreeNativeEnergyRead b) := by
  let f := signedFreeNativeEnergyRep z
  let g := weightAmp (fun k => ‖k‖) f
  have hValid : Amplitude g :=
    weightAmp_of_ae_ball (signedFreeNativeEnergyRep_valid z) (nativeRep_support z)
      measurable_norm (sq_nonneg b) (fun k hk => (abs_of_nonneg (norm_nonneg k)).trans_le hk)
  have hSupport : ∀ᵐ k ∂volume, k ∉ {k : Space3 | ‖k‖ ≤ b ^ 2} → g k = 0 := by
    filter_upwards [nativeRep_support z] with k hk hz
    have hzero : f k = 0 := hk (lt_of_not_ge hz)
    simp only [g, weightAmp, hzero, smul_zero]
  let y : SignedFreeNativeBand b := ⟨ampLp g, (faceAmpOfBand g hValid hSupport).2⟩
  refine ⟨y, frameRep_ext ?_⟩
  have hy : frameRep (signedFreeNativeEnergyRead b y) =ᵐ[volume] toEnergy units (frameRep y) := by
    change frameRep (ampLp (energyAmp (frameRep y))) =ᵐ[volume] toEnergy units (frameRep y)
    rw [← energyAmp_eq]
    exact frameRep_ampLp (energy_valid y)
  refine hy.trans (EventuallyEq.trans ?_ (nativeOmegaCoord_rep z).symm)
  filter_upwards [frameRep_ampLp hValid, signedFreeNativeEnergyRep_energy z] with k hk he
  change frameRep (y : RealFrameAmbient) k = g k at hk
  simp only [toEnergy, weightedAmp, hk, g, weightAmp, ← he]
  exact smul_comm _ _ _

/-- The frequency multiplier as a direction on the native deterministic energy chart. -/
def signedFreeNativeOmegaEnergy (b : ℝ) :
    SignedFreeNativeEnergy b →L[ℝ] SignedFreeNativeEnergy b :=
  ((screenSpace.subtypeL).comp (nativeOmegaCoord b)).codRestrict
    (LinearMap.range (signedFreeNativeEnergyRead b)) nativeOmegaCoord_range

theorem signedFreeNativeOmegaEnergy_norm (b : ℝ) :
    ‖signedFreeNativeOmegaEnergy b‖ ≤ b ^ 2 :=
  opNorm_le_bound _ (sq_nonneg b)
    (nativeEnergyMultiplier_le measurable_norm (sq_nonneg b) norm_nonneg)

theorem signedFreeNativeOmegaEnergy_coord {b : ℝ} (z : SignedFreeNativeEnergy b) :
    frameRep (signedFreeNativeOmegaEnergy b z : RealFrameAmbient) =ᵐ[volume]
      weightAmp (fun k => ‖k‖) (frameRep (z : RealFrameAmbient)) :=
  nativeOmegaCoord_rep z

theorem signedFreeNativeOmegaEnergy_rep {b : ℝ} (z : SignedFreeNativeEnergy b) :
    signedFreeNativeEnergyRep (signedFreeNativeOmegaEnergy b z) =ᵐ[volume]
      weightAmp (fun k => ‖k‖) (signedFreeNativeEnergyRep z) := by
  filter_upwards [nativeOmegaCoord_rep z] with k hk
  change toAmp units (frameRep (nativeOmegaCoord b z)) k =
    weightAmp (fun k => ‖k‖) (toAmp units (frameRep (z : RealFrameAmbient))) k
  simp only [toAmp, weightedAmp, weightAmp, hk]
  exact smul_comm _ _ _

/-- The unweighted native energy entering the cutoff equals the physical squared energy. -/
theorem signedFreeNative_cutoff_energy {b : ℝ} (z : SignedFreeNativeEnergy b) :
    normAmp (toEnergy units (signedFreeNativeEnergyRep z)) ^ 2 = ‖z‖ ^ 2 := by
  rw [signedFreeNativeEnergyRep_norm]

/-- The two scalar-cutoff terms evaluated at the same projected deterministic energy label. -/
def signedFreeNativeCutoffTerms {b : ℝ} (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F : SignedFreeNativeEnergy b → ℝ) (Pplus : SignedFreeNativeEnergy b →L[ℝ] SignedFreeNativeEnergy b)
    (z : SignedFreeNativeEnergy b) : ℝ :=
  let v := Pplus z
  let e := ‖v‖ ^ 2
  ((deriv χ e) ^ 2 + χ e * iteratedDeriv 2 χ e) * F v *
      ‖signedFreeNativeOmegaAmplitude hb v‖ ^ 2 +
    (χ e * deriv χ e) * fderiv ℝ F v (signedFreeNativeOmegaEnergy b v)

theorem signedFreeNativeCutoffTerms_read {b : ℝ} (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F : SignedFreeNativeEnergy b → ℝ) (Pplus : SignedFreeNativeEnergy b →L[ℝ] SignedFreeNativeEnergy b)
    (z : SignedFreeNativeEnergy b) :
    let v := Pplus z
    let e := normAmp (toEnergy units (signedFreeNativeEnergyRep v)) ^ 2
    let ωv := weightAmp (fun k => ‖k‖) (signedFreeNativeEnergyRep v)
    signedFreeNativeCutoffTerms hb χ F Pplus z =
      ((deriv χ e) ^ 2 + χ e * iteratedDeriv 2 χ e) * F v * normAmp ωv ^ 2 +
        (χ e * deriv χ e) * fderiv ℝ F v (signedFreeNativeOmegaEnergy b v) := by
  intro v e ωv
  dsimp only [signedFreeNativeCutoffTerms]
  rw [show e = ‖v‖ ^ 2 from signedFreeNative_cutoff_energy v,
    signedFreeNativeOmegaAmplitude_norm_eq]

theorem signedFreeNativeCutoffTerms_contDiff {b : ℝ} (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F : SignedFreeNativeEnergy b → ℝ) (Pplus : SignedFreeNativeEnergy b →L[ℝ] SignedFreeNativeEnergy b)
    (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 2 (signedFreeNativeCutoffTerms hb χ F Pplus) := by
  let e (v : SignedFreeNativeEnergy b) := ‖v‖ ^ 2
  have he : ContDiff ℝ 2 e := contDiff_id.norm_sq ℝ
  have hχ₀ : ContDiff ℝ 2 (χ ∘ e) := (hχ.of_le (by decide)).comp he
  have hχd : ContDiff ℝ 3 (deriv χ) := ContDiff.deriv' hχ
  have hχ₁ : ContDiff ℝ 2 (deriv χ ∘ e) := (hχd.of_le (by decide)).comp he
  have hχ₂ : ContDiff ℝ 2 (iteratedDeriv 2 χ ∘ e) := by
    rw [second_deriv_eq]
    exact (ContDiff.deriv' (n := 2) hχd).comp he
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by decide)
  have hD : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hA : ContDiff ℝ 2 (signedFreeNativeOmegaAmplitude hb) := (signedFreeNativeOmegaAmplitude hb).contDiff
  have hE : ContDiff ℝ 2 (signedFreeNativeOmegaEnergy b) := (signedFreeNativeOmegaEnergy b).contDiff
  exact ((((hχ₁.pow 2).add (hχ₀.mul hχ₂)).mul hF₂ |>.mul (hA.norm_sq ℝ)).add
    ((hχ₀.mul hχ₁).mul (hD.clm_apply hE))).comp Pplus.contDiff

end QG.Scalar.Fields
