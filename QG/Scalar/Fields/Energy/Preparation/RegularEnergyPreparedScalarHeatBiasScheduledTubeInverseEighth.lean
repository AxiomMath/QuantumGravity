import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeMeshBudget

/-! The two placement errors at the inverse-eighth bandwidth collar. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeCoefficientPlacedCover NativePlaneLocality
open QG.Scalar.Integration (ScheduleInputs)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-- The inverse-ninth native mesh rate buys a quarter of the inverse-eighth
placement collar on all paid activation dates and translations through
the installed bandwidth. -/
theorem regularHeatScheduledTube_projection_eighth {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j))
    (hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ y ∈ closedBall (0 : Space3) (s.band j),
        let w := DS.translate y (native R j (referencePath a i t))
        lpNorm (fun k => (S j).project w k sc - w k sc) 2 volume ≤
          (1 / s.band j ^ (8 : ℕ)) / 4 := by
  obtain ⟨C, _, hMesh⟩ := referencePath_native_projection_activation_le_cost a s
    (p := 10) (by decide) (fun j => 2 * s.band j)
    (fun j => mul_nonneg (by norm_num) ((s.slow s.band (by simp)).2.2 j).le) hPaid
  have hLate := eventually_active_stage_of_eventually <|
    (hProj.and ((s.slow s.band (by simp)).1.eventually_ge_atTop (8 * C))).mono fun _ h _ _ => h
  filter_upwards [hMesh, hLate, eventually_gt_atTop (0 : ℝ)] with R hMesh hLate hR j hj i t ht y hy
  let w := DS.translate y (native R j (referencePath a i t))
  have hw : Amplitude w := amplitude_translated
    (amplitude_native hR j ((a.ref i).evolution.lift _).2.2.1) y
  obtain ⟨hProject, hBand⟩ := hLate j hj
  have hEq (k : Space3) : (S j).project w k sc = nativeRadialPhysicalProject s j w k sc := by
    simpa [scalar, sc] using congrFun (congrFun (hProject w hw) k) sc
  change lpNorm (fun k => (S j).project w k sc - w k sc) 2 volume ≤ _
  simp_rw [hEq]
  refine (hMesh j hj i t ht y (mem_closedBall_zero_iff.mp hy)).trans ?_
  have hb := (s.slow s.band (by simp)).2.2 j
  calc
    _ = (2 * C / s.band j) / s.band j ^ (8 : ℕ) := by
      rw [show (10 : ℕ) = 8 + 1 + 1 by rfl, pow_succ, pow_succ]
      field_simp
    _ ≤ (1 / 4) / s.band j ^ (8 : ℕ) :=
      div_le_div_of_nonneg_right ((div_le_iff₀ hb).mpr (by linarith)) (by positivity)
    _ = _ := by ring

/-- The fitted scalar Fourier inverse-radius comparison spends a
quarter of the inverse-eighth placement collar on the same active dates. -/
theorem regularHeatScheduledTube_mismatch_eighth {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a)
    (hAmp : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool), ∀ t ∈ Icc 0 (2 * activation s R / R),
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      let w := native R j (referencePath a i t)
      lpNorm (fun k => z k sc - w k sc) 2 volume < (1 / s.band j ^ (8 : ℕ)) / 4 := by
  have hPower : ∀ᶠ j in atTop, s.band j ^ (8 : ℕ) ≤ Real.sqrt (r j) := by
    filter_upwards [(s.slow s.band (by simp)).2.1 (1 / 16) (by norm_num)] with j h
    have hb := (s.slow s.band (by simp)).2.2 j
    have hr : 0 ≤ r j := by unfold r; positivity
    rw [abs_of_pos hb, zero_add] at h
    calc
      _ ≤ (r j ^ (1 / 16 : ℝ)) ^ (8 : ℕ) := pow_le_pow_left₀ hb.le h _
      _ = Real.sqrt (r j) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
        norm_num
  have hB := eventually_active_stage_of_eventually (hPower.mono fun _ h _ _ => h)
  filter_upwards [hB, P.follows false, P.follows true, hAmp false, hAmp true,
    eventually_gt_atTop (0 : ℝ), Real.tendsto_sqrt_atTop.eventually_gt_atTop 32]
    with R hB hF hT hAf hAt hR hLarge j hj i f t ht
  have hb := (s.slow s.band (by simp)).2.2 j
  have hBand : s.band j ^ (8 : ℕ) ≤ 2 * Real.sqrt R := by
    refine (hB j hj).trans ((Real.sqrt_le_sqrt hj.2).trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hMain : 16 * s.band j ^ (8 : ℕ) < R := by
    have hS := mul_lt_mul_of_pos_right hLarge (Real.sqrt_pos.mpr hR)
    nlinarith only [hBand, hS, Real.sq_sqrt hR.le]
  have hQuarter : (4 : ℝ) / R < (1 / s.band j ^ (8 : ℕ)) / 4 := by
    rw [div_div]
    refine (lt_div_iff₀ (by positivity : 0 < s.band j ^ (8 : ℕ) * 4)).mpr ?_
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hR).mpr (by linarith)
  cases f
  · change lpNorm (fun k => native R j (referencePath a i t) k sc -
        native R j (referencePath a i t) k sc) 2 volume < _
    rw [show (fun k => native R j (referencePath a i t) k sc -
        native R j (referencePath a i t) k sc) = (0 : Space3 → ℂ) from funext fun _ => sub_self _,
      lpNorm_zero]
    positivity
  · have hMotion : motion s P.symbols R (P.z i R) t := by
      cases i
      · exact hF t ht
      · exact hT t ht
    have hy : Amplitude (toAmp units (P.z i R t)) := hMotion.2.1
    have hz : Amplitude (toAmp units (referencePath a i t)) :=
      ((a.ref i).evolution.lift _).2.2.1
    have hErr : lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹ := by
      cases i
      · exact hAf t ht
      · exact hAt t ht
    simp only [regularHeatScheduledPath, ite_true]
    rw [native_scalar_L2_mismatch_eq hR j hy hz]
    exact (mul_le_mul (active_ratio R j hj).2 hErr lpNorm_nonneg (by norm_num)).trans_lt
      (by simpa only [div_eq_mul_inv] using hQuarter)

end QG.Scalar.Fields
