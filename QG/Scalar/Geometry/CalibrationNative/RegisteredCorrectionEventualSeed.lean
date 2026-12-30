import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredDualSeed
import QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionRegisteredProbe
import QG.Scalar.Integration.Operations.RegisteredCommonClock

/-! The original correction seed with eventual support used only in its
subpower estimate. The measured wave identity holds at every dyad. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeCountPair NativeFractionPairOperator NativeTranslatedPairFit
open PhysicalCorrectionInstallation PhysicalCorrectionSeed PhysicalCorrectionVectorCoherent
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct PhysicalEnergyWindow
open private physical_fit_length_pos from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalDiagonal
open private native_pair_probe_norm_price_nonneg from
  QG.Scalar.Geometry.CalibrationNative.NativeFractionPairNormPrice
open private regularPairing_diagonal_window from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows
open private nativeCollar_sqrt_subpower from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

open private physicalWidePair_normalized_square_sum from QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrection

/-- On the physical wide pair, the capped removal and the vector coherent
operator give a self-adjoint correction seed with subpower norm. The
physical translation volume cancels the cubic dilation of the pair price.
The remaining quantities are the undilated probe norms, the inverse
annular lower edge, and the scalar and one-label middle norms. -/
theorem regularPhysicalCorrection_seed_family_of_eventual_support {H : Hilbert} (F : Sectors H)
    (c : Constants) {s : Schedule} (S : ∀ j, Stage s j) (wide : Plateau)
    (lower : ℕ → ℝ) (hlower : ∀ j, 0 < lower j)
    (hSupp : ∀ᶠ j in atTop, ∀ i k p, ‖k‖ ∉ Icc (lower j) ((s.band j) ^ 2) → (S j).probe i k p = 0)
    (A : ∀ j, RegularCutPairAnalysis H (Fin (S j).count))
    (hA : ∀ j, RegularCutPairRealizes F c s j wide
      (fun i => dilate (length c (r j)) ((S j).probe i)) (A j))
    (M : ℕ → Op H) (hM : ∀ j, IsSelfAdjoint (M j))
    (P : ℕ → DS.Modes) (g : ∀ j, QG.Scalar.Geometry.NativeAntiWickCoherent.MeshSpace (P j) → OneParticleLabel)
    (hg : ∀ j, Integrable (g j))
    (hAnnulus : subpower atTop r (fun j => (lower j)⁻¹) 0)
    (hProbe : subpower atTop r (fun j => native_pair_probe_norm_price (S j)) 0)
    (hScalar : subpower atTop r (fun j => ‖M j‖) 0)
    (hVector : subpower atTop r (fun j => ‖vectorIntegral F (P j) (g j) (hg j)‖) 0) :
    ∃ B : ℕ → H.E →L[ℂ] RemovalSpace,
      let V (j : ℕ) := vectorIntegral F (P j) (g j) (hg j)
      let D (j : ℕ) := correctionSeed F c.hbar (length c (r j)) (M j) (B j) (V j) (A j)
      (∀ j, IsSelfAdjoint (D j)) ∧ subpower atTop r (fun j => ‖D j‖) 0 ∧
      ∀ j, ‖B j‖ ≤ Real.sqrt (2 * wide.edge j) ∧
        ∀ i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
          (B j (spatialTranslation F c.hbar y (A j i k v y)) n : Modes 1 × Modes n → ℂ)
            =ᵐ[(dm 1).prod (dm n)] weightedWave F (activeWeight c s j)
              (spatialTranslation F c.hbar y (A j i k v y)) n := by
  classical
  choose B hB hWave using fun j => physical_correction_removal_exists F c s j wide (hA j)
  refine ⟨B, ?_⟩
  intro V D
  refine ⟨fun j => correctionSeed_selfAdjoint F c.hbar _ (M j) (hM j) _ _ _,
    ?_, fun j => ⟨hB j, hWave j⟩⟩
  let K (j : ℕ) := (‖M j‖ + 2 * Real.sqrt (2 * wide.edge j) * ‖V j‖) *
    ((2 * wide.edge j / lower j)^2 * native_pair_probe_norm_price (S j))
  have hEdge := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) wide.slow
  have hK : subpower atTop r K 0 := by
    apply tubeRatio_subpower_mul
      (tubeRatio_subpower_add hScalar (tubeRatio_subpower_mul
        (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) (nativeCollar_sqrt_subpower hEdge))
        hVector))
    exact tubeRatio_subpower_mul
      (by simpa only [div_eq_mul_inv] using
        (tubeRatio_subpower_pow (tubeRatio_subpower_mul hEdge hAnnulus) 2)) hProbe
  apply tubeRatio_subpower_of_paid_le hK
  filter_upwards [hSupp] with j hSuppJ
  refine ⟨norm_nonneg _, ?_⟩
  let L := length c (r j)
  have hL : 0 < L := physical_fit_length_pos c j
  have hC := correctionSeed_norm_le F c.hbar L (M j) (B j) (V j) (A j)
  rw [abs_of_nonneg (by positivity : 0 ≤ (L^3)⁻¹)] at hC
  simp only [← Finset.mul_sum] at hC
  calc
    _ ≤ (‖M j‖ + 2 * ‖B j‖ * ‖V j‖) * ((L^3)⁻¹ * ∑ i, ∑ k, ‖A j i k‖ ^ 2) := by
      exact hC.trans_eq (by ring)
    _ ≤ K j := by
      apply mul_le_mul
      · refine add_le_add_right ?_ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB j) (by norm_num)) (norm_nonneg _)
      · exact physicalWidePair_normalized_square_sum F c (S j) wide (hlower j) hSuppJ (hA j)
      · positivity
      · positivity

end QG.Scalar.Geometry

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Integration
open ScalarModel.BH (Schedule Plateau length r)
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
theorem physicalTrace_registeredCorrection_seed_of_eventual_support {H : Hilbert} (F : Sectors H)
    (c : Constants) {s : Schedule} (S : ∀ j, Stage s j) (wide : Plateau)
    (lower : ℕ → ℝ) (hlower : ∀ j, 0 < lower j)
    (hSupp : ∀ᶠ j in atTop, ∀ i k p, ‖k‖ ∉ Icc (lower j) ((s.band j)^2) → (S j).probe i k p = 0)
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
  obtain ⟨B, hD, hRate, hB⟩ := regularPhysicalCorrection_seed_family_of_eventual_support F c S wide lower hlower
    hSupp A hA M hM P g hg hAnnulus hProbe hScalar hVector
  exact ⟨hf, hfK, hg, B, hD, hRate, fun j => ⟨hMN j, hVN j, hB j⟩⟩

end QG.Scalar.Geometry


namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Integration
open QG.Scalar.Geometry.NativeFractionPairOperator

/-- Combine the original launch clearance with the prescribed paid outer
budget. The annulus uses the identical bank on the selected stage. -/
theorem regularPhysicalCorrection_registered_probe_eventual_annulus {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {base s : Schedule}
    (V : RegisteredFractionInstallation a s)
    (B : ∀ j, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) (s.m j))
    (hMatch : ∀ j, (B j).stageMatches (V.stage j))
    (hOuter : ∀ᶠ j in atTop, (B j).fixedCost ≤ 2 * s.band j) :
    ∃ lower : ℕ → ℝ, (∀ j, 0 < lower j) ∧
      subpower atTop r (fun j => (lower j)⁻¹) 0 ∧
      subpower atTop r (fun j => native_pair_probe_norm_price (V.stage j)) 0 ∧
      ∀ᶠ j in atTop, ∀ i k p, ‖k‖ ∉ Icc (lower j) ((s.band j)^2) → (V.stage j).probe i k p = 0 := by
  obtain ⟨lower, hLower, hInv, hNorm, hOff⟩ := regularPhysicalCorrection_registered_probe_clearance V
  refine ⟨lower, hLower, hInv, hNorm, ?_⟩
  exact hOuter.mono fun j hj => regularPhysicalCorrection_probe_annulus_of_paid_outer
    (B j) (hMatch j) (hOff j) hj

/-- The initial aperture of the actual common clock covers every dyad. -/
theorem registeredCorrection_commonClock_band {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra) (N j : ℕ) :
    2 ≤ (D.schedule N).band j := by
  rw [(D.timing N).2.2.2.1]
  unfold StageSchedule.regularBand
  apply le_trans _ (le_max_left _ _)
  unfold registeredClockGrowth
  linarith [Nat.cast_nonneg (α := ℝ) j]

end QG.Scalar.Geometry
