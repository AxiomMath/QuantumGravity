import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionLiteralCutoff
import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionEventualSeed

/-! The actual compact radial correction and its seed on the selected common clock. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Integration QG.Scalar.Geometry
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct PhysicalCorrectionVectorCoherent
open PhysicalCorrectionSeed PhysicalEnergyWindow NativeTranslatedPairFit NativeCountPair QG.Recognition
open private nativeCollar_sqrt_subpower from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

private theorem registeredCorrection_radius_pos (j : ℕ) : 0 < r j := pow_pos (by norm_num) _

private theorem registeredCorrection_length_pos (c : Constants) (j : ℕ) :
    0 < length c (r j) :=
  mul_pos (registeredCorrection_radius_pos j) (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))

theorem registeredCorrection_length_floor (c : Constants) :
    ∀ᶠ n in atTop, 1 ≤ length c (r n) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  filter_upwards [hr.eventually_ge_atTop (1 / c.length)] with j hj
  exact (div_le_iff₀ hc).mp hj

theorem physicalTrace_registeredCorrection_inactive_stage {s : Schedule} (hGate : s.χ = dyadicGate s.floor)
    {j : ℕ} (hj : j < s.floor) (F H : SignedFreeNativeEnergy (s.band j) → ℝ)
    (hb : 0 ≤ s.band j) :
    physicalTraceNativeCorrection hb (fun e => s.χ j (r j * e)) F H = 0 := by
  have hχ : (fun e => s.χ j (r j * e)) = 0 := by
    rw [hGate, (dyadicGate_inactive s.floor).1 j hj]
    rfl
  rw [hχ]
  funext z
  simp [physicalTraceNativeCorrection, signedFreeNativeCutoffTerms]

/-- The value and first derivative prices of the concrete radial correction
supply the coherent seed on the original registered wide analysis. Eventual
outer support suffices for the rate, with measured removal at every dyad.
The temporary length cap agrees with the physical length on all live
dyads and the normalized gate kills the correction at earlier dyads. -/
def PhysicalTraceRegisteredCommonClockSeed {K : Hilbert} (Q : Sectors K)
    (c : Constants) {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra) (N : ℕ) : Prop :=
    let s := D.schedule N
    ∀ (V : RegisteredFractionInstallation a s)
      {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F)
      (hOrder : 4 ≤ order) (shear : ℕ → Shear c) (white : ℕ → WhiteBasis)
      (strength t : ℕ → ℝ)
      (hStrength : subpower atTop r (fun j => strength j / length c (r j)) 0)
      (ht : subpower atTop r t 0)
      {base : Schedule}
      (bank : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
      (hMatch : ∀ j, (bank (s.m j)).stageMatches (V.stage j))
      (hOuter : ∀ᶠ j in atTop, (bank (s.m j)).fixedCost ≤ 2 * s.band j)
      (wide : Plateau) (rows : ∀ j, RegularCutPairAnalysis K (Fin (V.stage j).count))
      (hRows : ∀ j, RegularCutPairRealizes Q c s j wide
        (fun i => dilate (length c (r j)) ((V.stage j).probe i)) (rows j)),
    let hb := registeredCorrection_commonClock_band D N
    let P j := registeredAntiWickModes c j (nativeRadialScalarStage (V.stage j)).modes
    ∃ (U : ∀ j, SignedFreeNativeEnergy (s.band j) →L[ℝ] screenSpace →L[ℝ] screenSpace)
      (H : ∀ j, SignedFreeNativeEnergy (s.band j) → ℝ),
      let correction j := physicalTraceNativeCorrection ((by norm_num : (0 : ℝ) ≤ 2).trans (hb j))
        (fun e => s.χ j (r j * e))
        (physicalTraceNativeFitSymbol (V.stage j) (registeredCorrectionCollar V B j)) (H j)
      let f j := physicalTraceRegisteredCorrectionScalar c (V.stage j) (hb j) (correction j)
      let g j := physicalTraceRegisteredCorrectionVector c (V.stage j) (hb j) (correction j)
      (∀ j, ContDiff ℝ 2 (correction j)) ∧ (∀ j z, 2 < ‖z‖ → correction j z = 0) ∧
      (∀ j < s.floor, correction j = 0) ∧
      (∀ j (_hj : s.floor ≤ j) (x : SignedFreeNativeBand (s.band j)),
        U j ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict x) =
          t j • physicalWickShear (signedFreeNativeWickForm (shear j)
            (registeredCorrection_length_pos c j)
            (strength j) (frameRep x))) ∧
      (∀ j (x : SignedFreeNativeBand (s.band j)),
        (∀ y ∈ closedBall (0 : Space3) (s.band j),
          B.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel (V.stage j) (DS.translate y (frameRep x)))]
            nativeCollarLiteralQuotient (V.stage j) (F j)) →
        (∀ y ∉ closedBall (0 : Space3) (s.band j),
          probePower (V.stage j).probe ((V.stage j).project (DS.translate y (frameRep x))) ≤
            (V.stage j).edge / 2) →
        let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict x
        HasSum (fun i => s.χ j (r j * ‖z‖ ^ 2) ^ 2 *
            registeredCorrectionWhitePair (V.stage j) (F j) (U j) (white j) x i)
          (correction j z - registeredCorrectionLiteralCut (V.stage j) (F j) x)) ∧
      ∃ (C₀ C₁ : ℕ → ℝ)
        (hf : ∀ j, Continuous (f j)) (hfK : ∀ j, HasCompactSupport (f j))
        (hg : ∀ j, Integrable (g j)) (R : ℕ → K.E →L[ℂ] RemovalSpace),
        let M j := NativeAntiWickOperator.operator (Q.fock 1) (P j) (f j) (hf j) (hfK j)
        let V₁ j := vectorIntegral Q (P j) (g j) (hg j)
        let seed j := correctionSeed Q c.hbar (length c (r j)) (M j) (R j) (V₁ j) (rows j)
        subpower atTop r C₀ 0 ∧ subpower atTop r C₁ 0 ∧
        (∀ j z, |correction j z| ≤ C₀ j) ∧ (∀ j z, ‖fderiv ℝ (correction j) z‖ ≤ C₁ j) ∧
        (∀ j, IsSelfAdjoint (seed j)) ∧ subpower atTop r (fun j => ‖seed j‖) 0 ∧
        ∀ j, ‖M j‖ ≤ C₀ j ∧ ‖V₁ j‖ ≤ (3 / 2 : ℝ) * C₁ j ∧
          ‖R j‖ ≤ Real.sqrt (2 * wide.edge j) ∧
          ∀ i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
            (R j (spatialTranslation Q c.hbar y (rows j i k v y)) n :
              Boson.Removal.Modes 1 × Boson.Removal.Modes n → ℂ)
              =ᵐ[(Boson.Removal.dm 1).prod (Boson.Removal.dm n)]
              weightedWave Q (activeWeight c s j)

                (spatialTranslation Q c.hbar y (rows j i k v y)) n

theorem physicalTrace_registered_commonClock_correction_seed {K : Hilbert} (Q : Sectors K)
    (c : Constants) {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra) (N : ℕ) (hLengthFloor : 1 ≤ length c (r N)) :
    PhysicalTraceRegisteredCommonClockSeed Q c D N := by
  unfold PhysicalTraceRegisteredCommonClockSeed
  intro s V F order B hOrder shear white strength t hStrength ht base bank hMatch hOuter wide rows hRows hb P
  let L j := max 1 (length c (r j))
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hEll : 0 ≤ 1 + c.length := by positivity
  have hL (j : ℕ) : 1 ≤ L j ∧ L j ≤ (1 + c.length) * r j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    refine ⟨le_max_left _ _, max_le ?_ ?_⟩
    · nlinarith only [hr, mul_nonneg hc.le (registeredCorrection_radius_pos j).le]
    · unfold length
      nlinarith only [(registeredCorrection_radius_pos j).le]
  have hLiveLength (j : ℕ) (hj : s.floor ≤ j) : 1 ≤ length c (r j) := by
    have hj' : N ≤ j := by simpa only [s, (D.timing N).1] using hj
    have hr : r N ≤ r j := pow_le_pow_right₀ (by norm_num) hj'
    exact hLengthFloor.trans (mul_le_mul_of_nonneg_right hr hc.le)
  have hSlow : subpower atTop r (fun j => strength j / L j) 0 := by
    intro ε hε
    filter_upwards [hStrength ε hε, registeredCorrection_length_floor c] with j h hLen
    simpa only [L, max_eq_right hLen] using h
  have hGate : s.χ = dyadicGate s.floor := (D.timing N).2.2.2.2.2.1
  obtain ⟨U, H, W, _, _, _, hRead, hPrice, hWhite⟩ :=
    physicalTrace_registered_white_ball V B hOrder c shear white L strength t hEll hL hSlow ht hb
  let correction j := physicalTraceNativeCorrection ((by norm_num : (0 : ℝ) ≤ 2).trans (hb j))
    (fun e => s.χ j (r j * e))
    (physicalTraceNativeFitSymbol (V.stage j) (registeredCorrectionCollar V B j)) (H j)
  obtain ⟨hDiff, hOutside, C₀, C₁, hSlow₀, hSlow₁, hPrice₀, hPrice₁⟩ := hPrice hGate
  obtain ⟨lower, hLower, hInv, hNorm, hAnnulus⟩ :=
    regularPhysicalCorrection_registered_probe_eventual_annulus V (fun j => bank (s.m j)) hMatch hOuter
  obtain ⟨hf, hfK, hg, R, hAdjoint, hSeed, hMeasure⟩ :=
    physicalTrace_registeredCorrection_seed_of_eventual_support Q c V.stage wide lower hLower hAnnulus
      rows hRows hb correction (fun j => (hDiff j).of_le (by decide)) (fun _ => 2) hOutside
      C₀ C₁ hPrice₀ hPrice₁ hSlow₀ hSlow₁ hInv hNorm
  refine ⟨U, H, hDiff, hOutside, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact physicalTrace_registeredCorrection_inactive_stage hGate hj _ _ _
  · intro j hj x
    have hLengthEq : L j = length c (r j) := max_eq_right (hLiveLength j hj)
    have hWickLength (l : ℝ) (hl : 0 < l) (he : l = length c (r j)) :
        physicalWickShear (signedFreeNativeWickForm (shear j) hl (strength j) (frameRep x)) =
          physicalWickShear (signedFreeNativeWickForm (shear j)
            (registeredCorrection_length_pos c j) (strength j) (frameRep x)) := by
      subst l
      rfl
    exact (hRead j x).trans (congrArg (t j • ·) (hWickLength (L j) (zero_lt_one.trans_le (hL j).1) hLengthEq))
  · intro j x hIn hExt
    exact physicalTrace_registeredCorrection_literal_hasSum V B j (hb j) x (H j)
      (registeredCorrectionWhitePair (V.stage j) (F j) (U j) (white j) x)
      (hWhite j x hIn hExt) hIn hExt
  · exact ⟨C₀, C₁, hf, hfK, hg, R, hSlow₀, hSlow₁, hPrice₀, hPrice₁, hAdjoint, hSeed, hMeasure⟩

end QG.Scalar.Geometry
