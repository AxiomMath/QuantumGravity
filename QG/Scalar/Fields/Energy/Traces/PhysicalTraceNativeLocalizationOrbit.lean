import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization

/-! Exact orbit accounting of the localized correction on the upper band. -/

noncomputable section
open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private nativeCollar_weighted_amplitude from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private translated_rep_energy_valid from QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetCoordinates
open private physicalTrace_translate_pair_congr from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm
open private nativeNormalizerFloor nativeNormalizerFloor_eq nativeEnergyPlateau_eq from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}
private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

private theorem nativeRep_of_energyEq {b : ℝ} (z : SignedFreeNativeEnergy b) (g : Amp)
    (hg : Amplitude (toEnergy units g)) (h : (z : RealFrameAmbient) = ampLp (toEnergy units g)) :
    signedFreeNativeEnergyRep z =ᵐ[volume] g := by
  let f := signedFreeNativeEnergyRep z
  have hEnergy : toEnergy units f =ᵐ[volume] toEnergy units g := by
    apply (signedFreeNativeEnergyRep_energy _).trans
    rw [h]
    exact frameRep_ampLp hg
  refine (toAmp_toEnergy units f).symm.trans ?_
  refine EventuallyEq.trans ?_ (toAmp_toEnergy units g)
  filter_upwards [hEnergy] with k hk
  exact congrArg (fun v => (Real.sqrt (units.hbar * ‖k‖))⁻¹ • v) hk

private theorem nativeTranslatedRep {b : ℝ} (y : Space3) (z : SignedFreeNativeEnergy b) :
    signedFreeNativeEnergyRep (physicalTrace_translateNativeEnergy b y z) =ᵐ[volume]
      DS.translate y (signedFreeNativeEnergyRep z) :=
  nativeRep_of_energyEq _ _ (translated_rep_energy_valid y z) (physicalTrace_translateNativeEnergy_read b y z)

private theorem nativeProbePower_congr (S : Stage s j) {f g : Amp} (h : f =ᵐ[volume] g) (y : Space3) :
    regularEnergyProbePower S.probe (DS.translate y f) =
      regularEnergyProbePower S.probe (DS.translate y g) := by
  unfold regularEnergyProbePower
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun t : ℂ => ‖t‖ ^ 2) (physicalTrace_translate_pair_congr _ y h)

/-- The high-band annular row is exactly the original unprojected
translated probe power. -/
theorem physicalTrace_nativeAnnularPower_upper (S : Stage s j) (y : Space3) (z : E s j) :
    physicalTraceNativeAnnularPower S (physicalTrace_translateNativeEnergy (s.band j) y z) =
      probePower S.probe (DS.translate y (signedFreeNativeEnergyRep z)) := by
  unfold physicalTraceNativeAnnularPower
  rw [← regularEnergyProbePower_eq_stage]
  simpa only [translate_zero_amp] using nativeProbePower_congr S (nativeTranslatedRep y z) 0

/-- The other annular row is exactly the installed projected translated
probe power used by the collar. -/
theorem physicalTrace_nativeAnnularPower_projected (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (y : Space3) (z : E s j) :
    let S := nativeRadialScalarStage S₀
    physicalTraceNativeAnnularPower S (physicalTrace_installedMeshEnergy S₀ hb y z) =
      probePower S.probe (S.project (DS.translate y (signedFreeNativeEnergyRep z))) := by
  intro S
  let g := S.project (DS.translate y (signedFreeNativeEnergyRep z))
  have hRead : (physicalTrace_installedMeshEnergy S₀ hb y z : RealFrameAmbient) =
      ampLp (toEnergy units g) := by
    rw [physicalTrace_installedMeshEnergy_read]
    change _ = ampLp (toEnergy units ((nativeRadialScalarStage S₀).project _))
    rw [nativeRadialScalarStage_project]
  have hg : Amplitude (toEnergy units g) := nativeCollar_weighted_amplitude S _
  have hRep := nativeRep_of_energyEq _ _ hg hRead
  unfold physicalTraceNativeAnnularPower
  rw [← regularEnergyProbePower_eq_stage]
  simpa only [translate_zero_amp] using nativeProbePower_congr S hRep 0

/-- The upper-band translations retain the original native normalizer
exactly, independently of the correction numerator. -/
theorem physicalTrace_nativeNormalizer_translate (S : Stage s j) (y : Space3) (z : E s j) :
    physicalTraceNativeNormalizer S (physicalTrace_translateNativeEnergy (s.band j) y z) =
      physicalTraceNativeNormalizer S z := by
  unfold physicalTraceNativeNormalizer
  rw [← regularEnergyNormalization_translate S.probe S.cutoff (signedFreeNativeEnergyRep z) y]
  exact integral_congr_ae (.of_forall fun u => congrArg S.cutoff
    (nativeProbePower_congr S (nativeTranslatedRep y z) u))

/-- Before mesh compression, the original exterior quartet and the
uncompressed local correction recover the complete native correction.
The translation identity of the four-term numerator is an explicit input. -/
theorem physicalTrace_nativeLocalizedCorrection_orbit (S : Stage s j) (hb : 0 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {z : E s j} (hz : ‖z‖ ≤ R) (hD : 2 * δ ≤ physicalTraceNativeNormalizer S z)
    (hJ : ∀ y, physicalTraceNativeCorrection hb χ F H
      (physicalTrace_translateNativeEnergy (s.band j) y z) = physicalTraceNativeCorrection hb χ F H z) :
    let U := physicalTraceNativeLocalizedCorrection S hb χ F H δ R
    (∫ y : Space3, physicalTrace_installedExteriorWeight S z y *
      U (physicalTrace_translateNativeEnergy (s.band j) y z)) =
      physicalTraceNativeCorrection hb χ F H z := by
  intro U
  let C := physicalTraceNativeCorrection hb χ F H
  let D := physicalTraceNativeNormalizer S z
  let A (y : Space3) := regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep z))
  have hD₀ : D ≠ 0 := (show 0 < D from (by positivity : 0 < 2 * δ).trans_le hD).ne'
  have hPoint (y : Space3) : physicalTrace_installedExteriorWeight S z y *
      U (physicalTrace_translateNativeEnergy (s.band j) y z) = S.cutoff (A y) * (C z / D) := by
    let v := physicalTrace_translateNativeEnergy (s.band j) y z
    have hv : ‖v‖ ≤ R := (show ‖v‖ ≤ ‖z‖ by
      simpa only [one_mul] using le_of_opNorm_le _ (physicalTrace_translateNativeEnergy_norm _ y) z).trans hz
    have hA : physicalTraceNativeAnnularPower S v = A y := by
      unfold physicalTraceNativeAnnularPower A regularEnergyProbePower
      exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℂ => ‖t‖ ^ 2)
        (realFrame_pair_congr EventuallyEq.rfl (nativeTranslatedRep y z))
    have hDen : nativeNormalizerFloor δ (physicalTraceNativeNormalizer S v) = D := by
      rw [physicalTrace_nativeNormalizer_translate S y z]
      exact nativeNormalizerFloor_eq hδ hD
    change physicalTrace_installedExteriorWeight S z y * physicalTraceNativeLocalizedCorrection S hb χ F H δ R v = _
    rw [physicalTrace_installedExteriorWeight_read, physicalTraceNativeLocalizedCorrection,
      nativeEnergyPlateau_eq hR hv, hA, one_mul, hDen, hJ y]
    change A y ^ 2 * (S.cutoff (A y) / A y ^ 2 * (C z / D)) = _
    by_cases ha : A y = 0
    · have hcut : S.cutoff 0 = 0 := S.cutoffStep.2.2.2.1 _ S.edgePositive.le
      simp [ha, hcut]
    · rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 ha)]
  simp_rw [hPoint, integral_mul_const]
  change D * (C z / D) = C z
  exact mul_div_cancel₀ _ hD₀

end QG.Scalar.Fields
