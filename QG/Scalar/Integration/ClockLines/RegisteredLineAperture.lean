import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateRegisteredBank
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateCommonBank
import QG.Scalar.Geometry.CalibrationNative.NativeLaunchMismatch

/-! The paid unprojected aperture on the active native paths and their upper-band reads. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (FittedPath native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open private physicalTrace_translate_pair_congr from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm
open private tubeRatio_subpower_const tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private theorem lineNormalizer_highBand_eq {s : Schedule} {j : ℕ} (S : Stage s j)
    (hSupp : ∀ i k, (s.band j) ^ 2 < ‖k‖ → S.probe i k = 0)
    (u : Amp) (x : SignedFreeNativeBand (s.band j))
    (hx : frameRep x =ᵐ[volume] registeredTrace_highBand (s.band j) u) :
    physicalTraceNativeNormalizer (nativeRadialScalarStage S)
      ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict x) = normalization S.probe S.cutoff u := by
  let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict x
  have hRep : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) u :=
    (signedFreeNativeEnergyRep_read x).trans hx
  rw [physicalTraceNativeNormalizer, regularEnergyNormalization_eq_stage]
  change normalization S.probe S.cutoff (signedFreeNativeEnergyRep z) = normalization S.probe S.cutoff u
  unfold normalization QG.Canonical.BH.FractionSymbol.weight
  refine integral_congr_ae (.of_forall fun y => congrArg S.cutoff ?_)
  simp only [← regularEnergyProbePower_eq_stage S]
  unfold regularEnergyProbePower
  refine Finset.sum_congr rfl fun i _ => congrArg (fun v : ℂ => ‖v‖ ^ 2) ?_
  refine (physicalTrace_translate_pair_congr (S.probe i) y hRep).trans ?_
  unfold pairAmp
  refine integral_congr_ae (.of_forall fun k => ?_)
  by_cases hk : ‖k‖ ≤ (s.band j) ^ 2
  · simp [DS.translate, registeredTrace_highBand, hk]
  · simp [hSupp i k (lt_of_not_ge hk)]

/-- The common paid depth bank supplies the unprojected aperture floor
on both native paths at every active dyad, including on their upper-band reads. -/
theorem lineAperture_floor {J : ℝ} {a : QG.Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} (D : RegisteredClockStarts a A extra) (N : ℕ) :
    let s := D.schedule N
    ∀ {base : Schedule} (V : RegisteredFractionInstallation a s)
      (G : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
      (_hBank : ∀ j, (G (s.m j)).stageMatches (V.stage j))
      (_hOuter : ∀ j ≥ s.floor, (G (s.m j)).fixedCost ≤ 2 * s.band j)
      (P : FittedPath s a)
      (_hMatch : ∀ i, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹),
    ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j, active R j → ∀ f : Bool,
        let u := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        (G (s.m j)).l ≤ normalization (V.stage j).probe (V.stage j).cutoff u ∧
        ∀ x : SignedFreeNativeBand (s.band j),
          frameRep x =ᵐ[volume] registeredTrace_highBand (s.band j) u →
          let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict x
          (G (s.m j)).l ≤ physicalTraceNativeNormalizer (nativeRadialScalarStage (V.stage j)) z := by
  intro s base V G hBank hOuter P hMatch
  have hBandPos j := (s.slow s.band (by simp)).2.2 j
  have hBandSlow : subpower atTop r (fun j => 3 * s.band j) 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_const 3) (s.slow s.band (by simp)).2.1
  have hBandSmall : ∀ᶠ j in atTop, 2 * s.band j < r j := by
    filter_upwards [hBandSlow 1 (by norm_num)] with j hj
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (hBandPos j).le), zero_add, Real.rpow_one] at hj
    linarith only [hBandPos j, hj]
  have hLate : ∀ᶠ R in atTop, ∀ j, active R j → s.floor ≤ j ∧ 2 * s.band j < r j :=
    eventually_active_stage_of_eventually (((eventually_ge_atTop s.floor).and hBandSmall).mono
      fun _ hj _ _ => hj)
  obtain ⟨timing⟩ := (D.timing N).2.2.2.2.2.2.2
  intro i
  filter_upwards [P.follows i, hMatch i, hLate] with R hFollows hFit hRLate t ht j hj f u
  let S := V.stage j
  let B := G (s.m j)
  obtain ⟨hLive, hSmall⟩ := hRLate j hj
  have hCap : B.fixedCost ≤ 2 * s.band j := hOuter j hLive
  have hD : B.d⁻¹ < r j := (B.fixedCost_bounds.2.2.1.trans hCap).trans_lt hSmall
  have hR : 0 < R := active_real_pos hj
  have hr : 0 < r j := by unfold r; positivity
  have hRatio := active_ratio R j hj
  have hHeight : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
    apply max_le_max le_rfl
    exact_mod_cast (depth_four_le timing.steps timing.separated j)
  let τ := (a.ref i).evolution.launch 8 + t
  have hτ : τ ∈ regularHeatScheduledTubeSlab a (s.m j) i :=
    ⟨le_add_of_nonneg_right ht.1, add_le_add_right
      (ht.2.trans ((activation_relative_le_fourth s hj).trans
        (mul_le_mul_of_nonneg_left hHeight (by norm_num)))) _⟩
  let w := regularHeatScheduledPath (referencePath a) P.z f i R t
  let v := native R j (referencePath a i t)
  have hv : Amplitude (toAmp units (referencePath a i t)) := ((a.ref i).evolution.lift τ).2.2.1
  have hw : Amplitude (toAmp units w) := by
    cases f
    · exact hv
    · exact (hFollows t ht).2.1
  have hMismatch : lpNorm (fun k => toAmp units (w - referencePath a i t) k sc) 2 volume ≤ R⁻¹ := by
    cases f
    · change lpNorm (fun k => toAmp units (referencePath a i t - referencePath a i t) k sc) 2 volume ≤ R⁻¹
      rw [sub_self]
      simp [toAmp, weightedAmp, hR.le]
    · exact hFit t ht
  have hNear : lpNorm (fun k => u k sc - v k sc) 2 volume < B.d := by
    calc
      _ = (R / r j) * lpNorm (fun k => toAmp units (w - referencePath a i t) k sc) 2 volume :=
        NativeCoefficientPlacedCover.native_scalar_L2_mismatch_eq hR j hw hv
      _ ≤ (R / r j) * R⁻¹ := mul_le_mul_of_nonneg_left hMismatch (div_nonneg hR.le hr.le)
      _ = 1 / r j := by field_simp [hR.ne', hr.ne']
      _ < B.d := (div_lt_iff₀ hr).mpr (by
        have h : 1 / B.d < r j := by simpa only [one_div] using hD
        simpa only [mul_comm] using (div_lt_iff₀ B.dPositive).mp h)
  have hMargin : B.l ≤ normalization S.probe S.cutoff u := by
    have h := (B.margin i τ hτ _ hRatio u (NativePlaneLocality.amplitude_native hR j hw) hNear).2.2.2.1
    unfold normalization at h ⊢
    rw [B.matches_weight (hBank j) u]
    exact h
  refine ⟨hMargin, fun x hx => ?_⟩
  have hb : 1 ≤ s.band j := by
    linarith [s.aperture j, Real.log_nonneg (show 1 ≤ r j from one_le_pow₀ (by norm_num))]
  have hOuterBand : B.outer ≤ (s.band j)^2 := by
    nlinarith only [B.fixedCost_bounds.2.1.trans hCap, hb, sq_nonneg (s.band j - 1)]
  have hSupport i k (hk : (s.band j)^2 < ‖k‖) : S.probe i k = 0 := by
    rw [(regularEnergyGate_probeMatch_of_stageMatches _ (hBank j)).probe i]
    exact B.outerSupport _ k (hOuterBand.trans_lt hk)
  exact hMargin.trans_eq (lineNormalizer_highBand_eq S hSupport u x hx).symm


/-- The reciprocal of the aperture floor is paid by the live bank cost. -/
theorem lineAperture_reciprocal_subpower {J : ℝ} {a : QG.Canonical.BH.Pair J} {s base : Schedule}
    (G : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m)
    (hOuter : ∀ j ≥ s.floor, (G (s.m j)).fixedCost ≤ 2 * s.band j) :
    subpower atTop r (fun j => (G (s.m j)).l⁻¹) 0 := by
  have hSlow : subpower atTop r (fun j => 2 * s.band j) 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_const 2) (s.slow s.band (by simp)).2.1
  intro ε hε
  filter_upwards [hSlow ε hε, eventually_ge_atTop s.floor] with j hBand hj
  rw [abs_of_nonneg (inv_nonneg.mpr (G (s.m j)).lPositive.le)]
  exact ((G (s.m j)).fixedCost_bounds.2.2.2.2.1.trans (hOuter j hj)).trans
    ((le_abs_self _).trans hBand)

end QG.Scalar.Integration.RegisteredClockBlocks
