import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredDualMiddle
import QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrection

/-! Install the laboratory coherent symbols on the original wide pair. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Integration
open ScalarModel.BH (Schedule Plateau length r)
open NativeAntiWickCoherent (MeshSpace)
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct PhysicalCorrectionVectorCoherent
open PhysicalCorrectionSeed PhysicalEnergyWindow
open NativeTranslatedPairFit NativeCountPair QG.Recognition
open private tubeRatio_subpower_const tubeRatio_subpower_mul from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 4096

/-- The physical wide correction has a dimension-independent subpower
bound. Both terms use the registered dilated modes and normalized radius.
The capped removal uses the same laboratory sectors as the spatial
analysis. -/
theorem physicalTrace_registeredCorrection_seed {H : Hilbert} (F : Sectors H)
    (c : Constants) {s : Schedule} (S : ∀ j, Stage s j) (wide : Plateau)
    (lower : ℕ → ℝ) (hlower : ∀ j, 0 < lower j)
    (hSupp : ∀ j i k p, ‖k‖ ∉ Icc (lower j) ((s.band j)^2) → (S j).probe i k p = 0)
    (A : ∀ j, RegularCutPairAnalysis H (Fin (S j).count))
    (hA : ∀ j, RegularCutPairRealizes F c s j wide
      (fun i => dilate (length c (r j)) ((S j).probe i)) (A j))
    (hb : ∀ j, 2 ≤ s.band j)
    (U : ∀ j, SignedFreeNativeEnergy (s.band j) → ℝ)
    (hU : ∀ j, ContDiff ℝ 1 (U j))
    (R : ℕ → ℝ) (hOutside : ∀ j z, R j < ‖z‖ → U j z = 0)
    (C₀ C₁ : ℕ → ℝ)
    (hValue : ∀ j z, |U j z| ≤ C₀ j)
    (hSlope : ∀ j z, ‖fderiv ℝ (U j) z‖ ≤ C₁ j)
    (hSlow₀ : subpower atTop r C₀ 0) (hSlow₁ : subpower atTop r C₁ 0)
    (hAnnulus : subpower atTop r (fun j => (lower j)⁻¹) 0)
    (hProbe : subpower atTop r (fun j => NativeFractionPairOperator.native_pair_probe_norm_price (S j)) 0) :
    let P j := registeredAntiWickModes c j (nativeRadialScalarStage (S j)).modes
    let f j := physicalTraceRegisteredCorrectionScalar c (S j) (hb j) (U j)
    let g j := physicalTraceRegisteredCorrectionVector c (S j) (hb j) (U j)
    ∃ (hf : ∀ j, Continuous (f j)) (hfK : ∀ j, HasCompactSupport (f j))
      (hg : ∀ j, Integrable (g j)) (B : ℕ → H.E →L[ℂ] RemovalSpace),
      let M j := NativeAntiWickOperator.operator (F.fock 1) (P j) (f j) (hf j) (hfK j)
      let V j := vectorIntegral F (P j) (g j) (hg j)
      let D j := correctionSeed F c.hbar (length c (r j)) (M j) (B j) (V j) (A j)
      (∀ j, IsSelfAdjoint (D j)) ∧ subpower atTop r (fun j => ‖D j‖) 0 ∧
      ∀ j, ‖M j‖ ≤ C₀ j ∧ ‖V j‖ ≤ (3 / 2 : ℝ) * C₁ j ∧
        ‖B j‖ ≤ Real.sqrt (2 * wide.edge j) ∧
        ∀ i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
          (B j (spatialTranslation F c.hbar y (A j i k v y)) n :
            Boson.Removal.Modes 1 × Boson.Removal.Modes n → ℂ)
            =ᵐ[(Boson.Removal.dm 1).prod (Boson.Removal.dm n)]
            weightedWave F (activeWeight c s j)
              (spatialTranslation F c.hbar y (A j i k v y)) n := by
  intro P f g
  have hSupport (j : ℕ) := physicalTrace_registeredCorrection_support c (S j) (hb j)
    (U j) (hU j) (R j) (hOutside j)
  let hf (j : ℕ) : Continuous (f j) := (hSupport j).1
  let hfK (j : ℕ) : HasCompactSupport (f j) := (hSupport j).2.1
  let hg (j : ℕ) : Integrable (g j) :=
    (hSupport j).2.2.1.integrable_of_hasCompactSupport (hSupport j).2.2.2
  let M (j : ℕ) := NativeAntiWickOperator.operator (F.fock 1) (P j) (f j) (hf j) (hfK j)
  have hM (j : ℕ) : IsSelfAdjoint (M j) :=
    regularCoherentIntegral_selfAdjoint _ _ _
  have hMN (j : ℕ) : ‖M j‖ ≤ C₀ j :=
    NativeAntiWickOperator.operator_norm_le_sup (F.fock 1) (P j) (hf j) (hfK j)
      ((abs_nonneg _).trans (hValue j 0)) (fun q => hValue j _)
  have hVN (j : ℕ) : ‖vectorIntegral F (P j) (g j) (hg j)‖ ≤ (3 / 2 : ℝ) * C₁ j :=
    regularPhysicalCorrection_vectorIntegral_norm_le F (P j) (hg j)
      (mul_nonneg (by norm_num) ((norm_nonneg (fderiv ℝ (U j) 0)).trans (hSlope j 0))) fun q =>
        (physicalTrace_registeredCorrection_vector_norm c (S j) (hb j) (U j) q).trans
          (mul_le_mul_of_nonneg_left (hSlope j _) (by norm_num))
  have hScalar := tubeRatio_subpower_of_paid_le hSlow₀
    (Eventually.of_forall fun j => ⟨norm_nonneg (M j), hMN j⟩)
  have hVector := tubeRatio_subpower_of_paid_le
    (tubeRatio_subpower_mul (tubeRatio_subpower_const (3 / 2 : ℝ)) hSlow₁)
    (Eventually.of_forall fun j => ⟨norm_nonneg (vectorIntegral F (P j) (g j) (hg j)), hVN j⟩)
  obtain ⟨B, hD, hRate, hB⟩ := regularPhysicalCorrection_seed_family F c S wide lower hlower
    hSupp A hA M hM P g hg hAnnulus hProbe hScalar hVector
  exact ⟨hf, hfK, hg, B, hD, hRate, fun j => ⟨hMN j, hVN j, hB j⟩⟩

end QG.Scalar.Fields
