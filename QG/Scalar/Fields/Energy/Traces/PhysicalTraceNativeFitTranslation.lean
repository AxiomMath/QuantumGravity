import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffLegs

/-! Translation invariance of the original tapered free and fitted scalar. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private nativeTranslatedRep from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
open private physicalTrace_translate_label_congr physicalTrace_translate_pair_congr from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ} {b : ℝ}

/-- Translations preserve the physical energy norm of the full-band chart. -/
theorem physicalTrace_nativeTranslate_norm (y : Space3) (z : SignedFreeNativeEnergy b) :
    ‖physicalTrace_translateNativeEnergy b y z‖ = ‖z‖ := by
  rw [← signedFreeNativeEnergyRep_norm (physicalTrace_translateNativeEnergy b y z),
    ← signedFreeNativeEnergyRep_norm z]
  have he : toEnergy units (signedFreeNativeEnergyRep (physicalTrace_translateNativeEnergy b y z))
      =ᵐ[volume] toEnergy units (DS.translate y (signedFreeNativeEnergyRep z)) := by
    filter_upwards [nativeTranslatedRep y z] with k hk
    simp only [toEnergy, weightedAmp, hk]
  rw [normAmp_congr he, energy_translate, normAmp_translate_exact]

/-- The original exterior integral shifts its spatial variable. The
native free part retains the same energy norm after the real taper. -/
theorem physicalTrace_nativeFitSymbol_translate (S₀ : Stage s j)
    (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
    (x : Space3) (z : SignedFreeNativeEnergy b) :
    physicalTraceNativeFitSymbol S₀ β (physicalTrace_translateNativeEnergy b x z) =
      physicalTraceNativeFitSymbol S₀ β z := by
  let S := nativeRadialScalarStage S₀
  let u := signedFreeNativeEnergyRep z
  let v := signedFreeNativeEnergyRep (physicalTrace_translateNativeEnergy b x z)
  have he : v =ᵐ[volume] DS.translate x u := nativeTranslatedRep x z
  unfold physicalTraceNativeFitSymbol
  change regularEnergyNativeFree S v + _ = regularEnergyNativeFree S u + _
  congr 1
  · unfold regularEnergyNativeFree ScalarModel.BH.e₀
    let w (k : Space3) := S.taper ‖k‖
    have hrep : toEnergy units (weightedAmp v w) =ᵐ[volume]
        toEnergy units (weightedAmp (DS.translate x u) w) := by
      filter_upwards [he] with k hk
      simp only [toEnergy, weightedAmp, hk]
    have hWeight : weightedAmp (DS.translate x u) w = DS.translate x (weightedAmp u w) := by
      funext k
      exact smul_comm _ _ _
    rw [normAmp_congr hrep, hWeight, energy_translate, normAmp_translate_exact]
  · let g (y : Space3) := (regularEnergyProbePower S.probe (DS.translate y u)) ^ 2 *
        β (nativeCollarProjectedLabel S (DS.translate y u))
    rw [← integral_add_right_eq_self (μ := volume) g x]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change (regularEnergyProbePower S.probe (DS.translate y v)) ^ 2 *
      β (nativeCollarProjectedLabel S (DS.translate y v)) = g (y + x)
    have hPower : regularEnergyProbePower S.probe (DS.translate y v) =
        regularEnergyProbePower S.probe (DS.translate y (DS.translate x u)) := by
      simp only [regularEnergyProbePower, physicalTrace_translate_pair_congr _ y he]
    rw [hPower, physicalTrace_translate_projected_congr S y he]
    unfold g
    rw [QG.Canonical.BH.FractionSymbol.translate_add]

private theorem nativeEnergyRep_inj {u v : SignedFreeNativeEnergy b}
    (h : signedFreeNativeEnergyRep u =ᵐ[volume] signedFreeNativeEnergyRep v) : u = v := by
  apply Subtype.ext
  apply frameRep_ext
  refine (signedFreeNativeEnergyRep_energy u).symm.trans ?_
  refine EventuallyEq.trans ?_ (signedFreeNativeEnergyRep_energy v)
  filter_upwards [h] with k hk
  simp only [toEnergy, weightedAmp, hk]

private theorem nativeOmega_translate (x : Space3) (z : SignedFreeNativeEnergy b) :
    signedFreeNativeOmegaEnergy b (physicalTrace_translateNativeEnergy b x z) =
      physicalTrace_translateNativeEnergy b x (signedFreeNativeOmegaEnergy b z) := by
  apply nativeEnergyRep_inj
  refine (signedFreeNativeOmegaEnergy_rep _).trans ?_
  refine EventuallyEq.trans ?_ (nativeTranslatedRep x _).symm
  filter_upwards [nativeTranslatedRep x z, signedFreeNativeOmegaEnergy_rep z] with k h₁ h₂
  change ‖k‖ • signedFreeNativeEnergyRep (physicalTrace_translateNativeEnergy b x z) k =
    DS.translate x (signedFreeNativeEnergyRep (signedFreeNativeOmegaEnergy b z)) k
  rw [h₁]
  change ‖k‖ • (DS.translate x (signedFreeNativeEnergyRep z)) k =
    (_ : ℂ) • signedFreeNativeEnergyRep (signedFreeNativeOmegaEnergy b z) k
  rw [h₂]
  exact smul_comm _ _ _

private theorem nativeOmegaAmplitude_translate_norm (hb : 0 ≤ b) (x : Space3)
    (z : SignedFreeNativeEnergy b) :
    ‖signedFreeNativeOmegaAmplitude hb (physicalTrace_translateNativeEnergy b x z)‖ =
      ‖signedFreeNativeOmegaAmplitude hb z‖ := by
  simp only [signedFreeNativeOmegaAmplitude_norm_eq]
  have h : weightAmp (fun k => ‖k‖) (signedFreeNativeEnergyRep (physicalTrace_translateNativeEnergy b x z))
      =ᵐ[volume] DS.translate x (weightAmp (fun k => ‖k‖) (signedFreeNativeEnergyRep z)) := by
    filter_upwards [nativeTranslatedRep x z] with k hk
    change ‖k‖ • signedFreeNativeEnergyRep (physicalTrace_translateNativeEnergy b x z) k = _
    rw [hk]
    exact smul_comm _ _ _
  rw [normAmp_congr h, normAmp_translate_exact]

/-- Both physical energy-cutoff terms are translation invariant for a
translation-invariant differentiable fitted scalar. The direction in the
last term is the original Fourier frequency multiplier. -/
theorem physicalTrace_nativeCutoffTerms_translate (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F : SignedFreeNativeEnergy b → ℝ) (hF : Differentiable ℝ F)
    (x : Space3) (hInv : ∀ z, F (physicalTrace_translateNativeEnergy b x z) = F z)
    (z : SignedFreeNativeEnergy b) :
    signedFreeNativeCutoffTerms hb χ F (ContinuousLinearMap.id ℝ _)
        (physicalTrace_translateNativeEnergy b x z) =
      signedFreeNativeCutoffTerms hb χ F (ContinuousLinearMap.id ℝ _) z := by
  let Q := physicalTrace_translateNativeEnergy b x
  have hEq : F ∘ Q = F := funext hInv
  have hDeriv : (fderiv ℝ F (Q z)).comp Q = fderiv ℝ F z :=
    ((hF (Q z)).hasFDerivAt.comp z Q.hasFDerivAt).fderiv.symm.trans (congrArg (fun f => fderiv ℝ f z) hEq)
  have hDir :
      fderiv ℝ F (Q z) (signedFreeNativeOmegaEnergy b (Q z)) =
        fderiv ℝ F z (signedFreeNativeOmegaEnergy b z) := by
    rw [nativeOmega_translate]
    exact congrArg (fun L : SignedFreeNativeEnergy b →L[ℝ] ℝ => L (signedFreeNativeOmegaEnergy b z)) hDeriv
  unfold signedFreeNativeCutoffTerms
  simp only [ContinuousLinearMap.id_apply]
  change _ * F (Q z) * ‖signedFreeNativeOmegaAmplitude hb (Q z)‖ ^ 2 +
    _ * fderiv ℝ F (Q z) (signedFreeNativeOmegaEnergy b (Q z)) = _
  rw [physicalTrace_nativeTranslate_norm, nativeOmegaAmplitude_translate_norm, hInv, hDir]

end QG.Scalar.Fields
