import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation
import QG.Scalar.Geometry.CalibrationNative.NativeLaunchMismatch

/-! The two placement costs on the original growing activation slabs. -/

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

/-- The paid reference cost and the installed scalar mesh identity spend one
quarter of a fixed inverse-seventh-band placement width. The estimate
holds on the original active slab and all translations through the bandwidth. -/
theorem regularHeatScheduledTube_projection_quarter {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {s : Schedule} (S : ∀ j, Stage s j) (mReg : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hPaid : ∀ᶠ j in atTop,
      ReferenceActivationCost a s 10 j (r j ^ ScheduleInputs.exponent (s.m j)))
    (hReg : ∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
      (2 : ℝ) ^ (j / mReg j) ≤ s.band j)
    (hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ x ∈ closedBall (0 : Space3) (s.band j),
        let w := DS.translate x (native R j (referencePath a i t))
        lpNorm (fun k => (S j).project w k sc - w k sc) 2 volume ≤
          (c / s.band j ^ (7 : ℕ)) / 4 := by
  have hMesh := referencePath_native_projection_activation_of_clockCap a s mReg hPaid hReg
  have hSlow := (s.slow s.band (by simp)).1
  have hLate := eventually_active_stage_of_eventually
    ((hProj.and (hSlow.eventually_ge_atTop (4 / c))).mono fun _ h _ _ => h)
  filter_upwards [hMesh, hLate, eventually_gt_atTop (0 : ℝ)] with R hMesh hLate hR j hj i t ht x hx
  simp only [mem_closedBall_zero_iff] at hx
  let w := DS.translate x (native R j (referencePath a i t))
  have hw : Amplitude w := amplitude_translated
    (amplitude_native hR j ((a.ref i).evolution.lift _).2.2.1) x
  have hProjScalar := (hLate j hj).1 w hw
  have hEq (k : Space3) : (S j).project w k sc = nativeRadialPhysicalProject s j w k sc := by
    simpa [scalar, sc] using congrFun (congrFun hProjScalar k) sc
  change lpNorm (fun k => (S j).project w k sc - w k sc) 2 volume ≤ _
  simp_rw [hEq]
  refine (hMesh j hj i t ht x hx).trans ?_
  have hb := (s.slow s.band (by simp)).2.2 j
  have hbc : 4 ≤ s.band j * c := (div_le_iff₀ hc).mp (hLate j hj).2
  calc
    1 / s.band j ^ (8 : ℕ) = (s.band j)⁻¹ / s.band j ^ (7 : ℕ) := by
      rw [show (8 : ℕ) = 7 + 1 by rfl, pow_succ, mul_comm, ← div_div, one_div]
    _ ≤ (c / 4) / s.band j ^ (7 : ℕ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (inv_le_iff_one_le_mul₀ hb).mpr (by nlinarith only [hbc])
    _ = (c / s.band j ^ (7 : ℕ)) / 4 := by ring

private theorem scheduledTube_band_pow_le_sqrt (s : Schedule) :
    ∀ᶠ j in atTop, s.band j ^ (7 : ℕ) ≤ Real.sqrt (r j) := by
  have hSlow := (s.slow s.band (by simp)).2.1
  filter_upwards [hSlow (1 / 14) (by norm_num)] with j hj
  have hb := (s.slow s.band (by simp)).2.2 j
  have hr : 0 ≤ r j := by unfold r; positivity
  rw [abs_of_pos hb, zero_add] at hj
  calc
    _ ≤ (r j ^ (1 / 14 : ℝ)) ^ (7 : ℕ) := pow_le_pow_left₀ hb.le hj _
    _ = Real.sqrt (r j) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
      norm_num

/-- A single inverse-radius scalar Fourier comparison pays the fitted
placement quarter on all active dyads with inverse-seventh-band width.
The fitted and reference amplitudes are those of the original paths. -/
theorem regularHeatScheduledTube_mismatch_quarter {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) {c : ℝ} (hc : 0 < c)
    (hAmp : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool), ∀ t ∈ Icc 0 (2 * activation s R / R),
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      let w := native R j (referencePath a i t)
      lpNorm (fun k => z k sc - w k sc) 2 volume < (c / s.band j ^ (7 : ℕ)) / 4 := by
  have hB := eventually_active_stage_of_eventually
    ((scheduledTube_band_pow_le_sqrt s).mono fun _ h _ _ => h)
  filter_upwards [hB, P.follows false, P.follows true, hAmp false, hAmp true,
    eventually_gt_atTop (0 : ℝ),
    Real.tendsto_sqrt_atTop.eventually_gt_atTop (32 / c)] with R hB hF hT hAf hAt hR hLarge j hj i f t ht
  have hb := (s.slow s.band (by simp)).2.2 j
  have hC : (4 : ℝ) / R < (c / s.band j ^ (7 : ℕ)) / 4 := by
    have hS : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    have hBand : s.band j ^ (7 : ℕ) ≤ 2 * Real.sqrt R := by
      refine (hB j hj).trans ((Real.sqrt_le_sqrt hj.2).trans_eq ?_)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hMul : 32 < Real.sqrt R * c := (div_lt_iff₀ hc).mp hLarge
    have hMain : 16 * s.band j ^ (7 : ℕ) < c * R := by
      have hStart := mul_le_mul_of_nonneg_left hBand (by norm_num : (0 : ℝ) ≤ 16)
      have hStop := mul_lt_mul_of_pos_right hMul hS
      rw [mul_comm (Real.sqrt R) c, mul_assoc, ← pow_two, Real.sq_sqrt hR.le] at hStop
      linarith
    rw [div_div]
    refine (lt_div_iff₀ (by positivity : 0 < s.band j ^ (7 : ℕ) * 4)).mpr ?_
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
    have h := (active_ratio R j hj).2
    exact (mul_le_mul h hErr lpNorm_nonneg (by norm_num)).trans_lt
      (by simpa only [div_eq_mul_inv] using hC)

end QG.Scalar.Fields
