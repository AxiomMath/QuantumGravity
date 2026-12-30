import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredJetPrice

/-! Separate the infrared error of the installed schedule from the
growing-order accuracy selected by the earlier bandwidth. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open QG.Scalar.Integration QG.Canonical.ClockMargins
open ScalarModel.BH (Schedule r active units activation)
open private gateRatio_pos gateNative_amplitude gateNative_energy gateNative_scalar
  gateTranslated_scalar gateScalarEnergy_eq gateNative_infrared_of_pointwise
  gateCompact_native_infrared_envelope from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private physicalTrace_toEnergy_sub from QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementFitted
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private StageSchedule.dyadicDepth_eventually radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

/-- Weighted Fourier complement of the installed mesh on the active `b²` band. -/
def physicalTraceRegisteredComplement (s : Schedule) (j : ℕ) (u : Amp) : Amp :=
  toEnergy units (registeredTrace_highBand (s.band j) u - nativeRadialPhysicalProject s j u)

section Reference

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A single infrared constant and a fixed higher-order constant at each order
bound the physical complement uniformly in the schedule and dyad. The retained
mesh floor uses the installed schedule's depth and the mesh ceiling is `2b`. -/
theorem physicalTrace_compact_native_complement_separate (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H) :
    ∃ K ≥ (0 : ℝ), ∃ C : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧
      ∀ q (s : Schedule) (j : ℕ), 2 ≤ s.band j →
        ∀ t ∈ I, ∀ R : ℝ, R / r j ∈ Icc H⁻¹ H → ∀ y : Space3, ‖y‖ ≤ s.band j →
          let e := physicalTraceRegisteredComplement s j (DS.translate y (native R j (A.y t)))
          X 0 e ∧ xNorm 0 e ≤
            K * s.band j * ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j) +
              C q / s.band j ^ q := by
  obtain ⟨C₀, hC₀, hEnv⟩ := gateCompact_native_infrared_envelope A hI hH
  let K₀ := 3 * C₀ * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)
  let K := (2 * Real.sqrt units.hbar) * K₀
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  choose M hM hMom using fun q : ℕ =>
    physicalTrace_compact_installed_native_higher_moment A hI hH (q + 2)
  choose B hB hBnorm using fun q : ℕ => continuation_compact_xNorm_bound A hI q
  let D (q : ℕ) := Real.sqrt H * H ^ q * B q
  have hD (q : ℕ) : 0 ≤ D q := by
    have := hB q
    dsimp only [D]
    positivity
  let C (q : ℕ) := (2 * Real.sqrt units.hbar) *
    (D (q + 1) / Real.sqrt units.hbar + M q) + D q
  have hC (q : ℕ) : 0 ≤ C q := by
    have := hD q
    have := hD (q + 1)
    have := hM q
    dsimp only [C]
    positivity
  refine ⟨K, hK, C, hC, ?_⟩
  intro q s j hb₂ t ht R hR y hy e
  let b := s.band j
  let z := DS.translate y (native R j (A.y t))
  let ι := (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 2).trans hb₂
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hR₀ := gateRatio_pos hH hR
  have hz := amplitude_translated (gateNative_amplitude A t R j hR₀) y
  have hScalar := gateNative_scalar A t R j hR₀
  have hLow := gateNative_infrared_of_pointwise A t R s j hR₀ hC₀
    (by
      filter_upwards [hEnv t ht R j hR] with k hk hkn _
      exact (hk hkn).trans (div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hC₀ (abs_nonneg (Real.log ‖k‖))]) (Real.sqrt_nonneg _))) y
  have hNative (p : ℕ) := gateNative_energy A t R j p hH hR
  have hNativeBound (p : ℕ) : xNorm p (toEnergy units (native R j (A.y t))) ≤ D p :=
    (hNative p).2.trans (mul_le_mul_of_nonneg_left (hBnorm p t ht) (by positivity))
  have hScalarEnergy := gateScalarEnergy_eq hScalar
  have hXS : X (q + 1) (toEnergy units (scalar (native R j (A.y t)))) :=
    (amplitude_congr (xWeight_congr hScalarEnergy)).mpr (hNative (q + 1)).1
  have hHigh := (scalar_translated_high_tail_le hb (q + 1) hXS y).trans
    (div_le_div_of_nonneg_right
      ((xNorm_eq_of_ae (q + 1) hScalarEnergy).le.trans (hNativeBound (q + 1))) (by positivity))
  obtain ⟨hSum, hHmom⟩ := hMom q s j t ht R hR y hy
  have hMq := hM q
  have hTrunc : M q * b ^ (4 * (q + 2) + 1) / b ^ (32 * (q + 2)) ≤ M q / b ^ (q + 1) := by
    calc
      _ ≤ M q * b ^ (4 * (q + 2) + 1) / b ^ ((q + 1) + (4 * (q + 2) + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hb (by omega))
      _ = _ := by rw [pow_add]; field_simp; simp only [pow_add]; ring
  have hAmp : normAmp (nativeRadialPhysicalProject s j z - z) ≤
      K₀ * ι + (D (q + 1) / Real.sqrt units.hbar + M q) / b ^ (q + 1) := by
    rw [regularEnergyPrepared_native_meshError_scalar s j hz (gateTranslated_scalar hScalar y)]
    refine (nativeRadialPhysicalProject_scalar_error_of_moment (q + 2) z hz hb₀ hSum).trans ?_
    have hCombined := add_le_add (add_le_add hLow hHigh)
      ((div_le_div_of_nonneg_right hHmom (by positivity)).trans hTrunc)
    refine hCombined.trans_eq ?_
    change K₀ * ι + D (q + 1) / (Real.sqrt units.hbar * b ^ (q + 1)) + M q / b ^ (q + 1) = _
    rw [add_assoc, ← div_div, ← add_div]
  have hZX : X q (toEnergy units z) := by
    change X q (toEnergy units (DS.translate y (native R j (A.y t))))
    rw [energy_translate]
    exact X_translate (hNative q).1 y
  have hZnorm : xNorm q (toEnergy units z) ≤ D q := by
    change xNorm q (toEnergy units (DS.translate y (native R j (A.y t)))) ≤ _
    rw [energy_translate, xNorm_translate]
    exact hNativeBound q
  obtain ⟨hErrX, hErr⟩ := nativeRadialPhysicalProject_reference_energy_le s j 0 q hz
    (by simpa only [Nat.zero_add] using hZX)
  obtain ⟨hCompX, hComp⟩ := physicalTrace_native_complement_le s j 0 z hb₂ hErrX
  refine ⟨hCompX, hComp.trans (hErr.trans ?_)⟩
  simp only [pow_zero, one_mul, Nat.zero_add, pow_one]
  have hInv : (2 * b)⁻¹ ≤ b⁻¹ :=
    inv_anti₀ hb₀ (le_mul_of_one_le_left hb₀.le (by norm_num))
  calc
    _ ≤ (2 * Real.sqrt units.hbar * b) *
          (K₀ * ι + (D (q + 1) / Real.sqrt units.hbar + M q) / b ^ (q + 1)) +
        b⁻¹ ^ q * D q :=
      add_le_add (mul_le_mul_of_nonneg_left hAmp (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hInv q) hZnorm (xNorm_nonneg _ _) (by positivity))
    _ = _ := by
      dsimp only [K, C]
      rw [pow_succ b q, inv_pow]
      field_simp
      ring

end Reference

/-- On the fitted path the physical error from the reference complement
acquires the separate price from the existing fitted-path comparison. -/
theorem physicalTrace_registered_fitted_tail {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a)
    (i : Bool) (n : ℕ) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, active R j →
      ∀ y : Space3, ∀ E : ℝ,
        let Q := physicalTraceRegisteredComplement s j
        let v := DS.translate y (native R j (P.z i R t))
        let w := DS.translate y (native R j (referencePath a i t))
        X 0 (Q w) → xNorm 0 (Q w) ≤ E →
        X 0 (Q v) ∧ xNorm 0 (Q v) ≤ E + 6 * (R ^ n)⁻¹ := by
  filter_upwards [fittedPath_native_complement_energy_error P i 0 n] with R hR t ht j hj y E Q v w hw hE
  obtain ⟨hDiff, hPrice⟩ := hR t ht j hj y
  have he : Q v - Q w = toEnergy units
      ((registeredTrace_highBand (s.band j) v - nativeRadialPhysicalProject s j v) -
        (registeredTrace_highBand (s.band j) w - nativeRadialPhysicalProject s j w)) := by
    unfold Q physicalTraceRegisteredComplement
    exact (physicalTrace_toEnergy_sub _ _).symm
  have hDiff' : X 0 (Q v - Q w) := he.symm ▸ hDiff
  have hPrice' : xNorm 0 (Q v - Q w) ≤ 6 * (R ^ n)⁻¹ := by
    rw [he]
    convert hPrice using 1; norm_num
  have hSum : Q v - Q w + Q w = Q v := sub_add_cancel _ _
  rw [← hSum]
  exact ⟨x_add hDiff' hw, (xNorm_add_le hDiff' hw).trans ((add_le_add hPrice' hE).trans_eq (add_comm _ _))⟩


section Clock

variable {J : ℝ} {a : QG.Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}

/-- The earlier depth already dominates the date window of the later clock on
every active dyad. -/
private theorem registeredJet_activation_window (D : RegisteredClockStarts a A extra) (N : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      2 * activation (D.schedule N) R / R ≤
        200 * max 100 ((D.early.dyadicDepth j : ℝ) + 1) := by
  let s := D.schedule N
  have hStep := D.clock.dyadicDepth_spacing D.p D.start D.gap
  have hStage : ∀ᶠ j in atTop, s.h (j + 4) ≤ max 100 ((D.early.dyadicDepth j : ℝ) + 1) := by
    have hLater := StageSchedule.withTests_eventually D.early (fun n => (n + 16)^3) D.clock
    filter_upwards [StageSchedule.dyadicDepth_eventually D.clock, radialDyad_tendsto.eventually hLater]
      with j hDepth hClock
    let n := D.clock.index (r j)
    have hSquare : 0 < (n + 16)^2 := pow_pos (by omega) _
    have hIndex : (n + 16)^3 ≤ D.early.index (r j) := hClock.1
    have hDom : n ≤ D.early.dyadicDepth j := by
      have hCube : n + 16 ≤ (n + 16)^3 := by
        rw [pow_succ']
        exact Nat.le_mul_of_pos_right _ hSquare
      exact (Nat.le_add_right n 16).trans (hCube.trans (hIndex.trans (le_max_right _ _)))
    have hNext := depth_four_le hStep.1 hStep.2 j
    rw [hDepth] at hNext
    rw [(D.timing N).2.1, StageSchedule.clockHeight]
    apply max_le_max le_rfl
    exact_mod_cast hNext.trans (Nat.add_le_add_right hDom 1)
  have hPay := eventually_active_stage_of_eventually
    (p := fun j _ => s.h (j + 4) ≤ max 100 ((D.early.dyadicDepth j : ℝ) + 1))
    (hStage.mono fun _ hj _ _ => hj)
  filter_upwards [hPay] with R hR j hj
  exact (activation_relative_le_fourth s hj).trans (mul_le_mul_of_nonneg_left (hR j hj) (by norm_num))

/-- Before the common starts, the two compact continuations determine a finite cost for
each earlier depth. If the early inputs pay it, the actual reference tail has the selected
high-band accuracy plus the installed infrared term. -/
theorem physicalTrace_registered_reference_selected (a : QG.Canonical.BH.Pair J) :
    ∃ cost : ℕ → ℝ, (∀ m, 0 ≤ cost m) ∧
      ∀ {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
        (D : RegisteredClockStarts a A extra) (N : ℕ),
      (∀ᶠ j in atTop, cost (D.early.dyadicDepth j) ≤ (D.schedule N).band j) →
      ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
        ∀ t ∈ Icc 0 (2 * activation (D.schedule N) R / R), ∀ y : Space3, ‖y‖ ≤ (D.schedule N).band j →
        let s := D.schedule N
        let b := s.band j
        let e := physicalTraceRegisteredComplement s j (DS.translate y (native R j (referencePath a i t)))
        X 0 e ∧ xNorm 0 e ≤
          b ^ 2 * ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j) +
          (b ^ (D.early.dyadicDepth j ^ 2))⁻¹ := by
  let finish (m : ℕ) := 200 * max 100 ((m : ℝ) + 1)
  let date (i : Bool) := (a.ref i).evolution.launch 8
  choose K hK C hC hBound using fun (m : ℕ) (i : Bool) =>
    physicalTrace_compact_native_complement_separate (a.ref i).evolution
      (I := Icc (date i) (date i + finish m)) isCompact_Icc (H := 4) (by norm_num)
  let cost (m : ℕ) := max (max (K m false) (K m true))
    (max (C m false (m^2+1)) (C m true (m^2+1)))
  have hCost (m : ℕ) : 0 ≤ cost m :=
    (hK m false).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨cost, hCost, ?_⟩
  intro A extra D N hPay
  let S := D.schedule N
  have hBand := (S.slow S.band (by simp)).1.eventually_ge_atTop 2
  have hStage := eventually_active_stage_of_eventually
    (p := fun j _ => cost (D.early.dyadicDepth j) ≤ S.band j ∧ 2 ≤ S.band j)
    ((hPay.and hBand).mono fun _ h _ _ => h)
  filter_upwards [registeredJet_activation_window D N, hStage] with R hDates hStages j hj i t ht y hy s b e
  let m := D.early.dyadicDepth j
  obtain ⟨hPay, hb⟩ := hStages j hj
  have hb₀ : 0 < b := (by norm_num : (0 : ℝ) < 2).trans_le hb
  have hDate : date i + t ∈ Icc (date i) (date i + finish m) :=
    ⟨le_add_of_nonneg_right ht.1, add_le_add_right (ht.2.trans (hDates j hj)) _⟩
  have hRatio : R / r j ∈ Icc ((4 : ℝ)⁻¹) 4 := by simpa only [one_div] using active_ratio R j hj
  obtain ⟨hX, hTail⟩ := hBound m i (m^2 + 1) s j hb (date i + t) hDate R hRatio y hy
  have hKcost : K m i ≤ cost m := by
    cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have hCcost : C m i (m^2+1) ≤ cost m := by
    cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let ir := (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hLog := Real.log_nonneg hr
  have hir : 0 ≤ ir := by dsimp only [ir]; positivity
  refine ⟨hX, hTail.trans (add_le_add ?_ ?_)⟩
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hKcost.trans hPay) hb₀.le) hir
  · refine (div_le_div_of_nonneg_right (hCcost.trans hPay) (by positivity : 0 ≤ b ^ (m^2+1))).trans_eq ?_
    rw [pow_succ, mul_comm, div_mul_eq_div_div, div_self hb₀.ne', one_div]

/-- The finite growing-order price can be inserted as an eventual test at each
early depth. This proof uses the actual starts of the supplied early clock. -/
theorem physicalTrace_registered_reference_test_paid (D : RegisteredClockStarts a A extra)
    (N : ℕ) (cost : ℕ → ℝ)
    (hTest : ∀ m R, A.test m R → cost m ≤ 1 + Real.log R) :
    ∀ᶠ j in atTop, cost (D.early.dyadicDepth j) ≤ (D.schedule N).band j := by
  filter_upwards [StageSchedule.dyadicDepth_eventually D.early, radialDyad_tendsto.eventually D.early.indexEventually]
    with j hDepth hStage
  rw [hDepth]
  exact (hTest _ _ (hStage.2.1 _ (Nat.le_succ _)).1).trans ((D.schedule N).aperture j)


/-- The high-order reference price is a fixed eventual test at each early
depth, so it can be included before the common starts are chosen. -/
def physicalTraceRegisteredReferenceInputs (A : ScheduleInputs) (cost : ℕ → ℝ) : ScheduleInputs :=
  { A with
    test := fun m R => A.test m R ∧ cost m ≤ 1 + Real.log R
    testEventually := fun m => (A.testEventually m).and (by
      filter_upwards [eventually_ge_atTop (Real.exp (cost m - 1))] with R hR
      have h := Real.log_le_log (Real.exp_pos _) hR
      rw [Real.log_exp] at h
      linarith) }

/-- The registered common clock selected with the additional early test has
the required numerical price on its original bandwidth and dyads. -/
theorem physicalTrace_registered_reference_inputs_paid
    (cost : ℕ → ℝ)
    {extra : StageSchedule (physicalTraceRegisteredReferenceInputs A cost) → ScheduleInputs}
    (D : RegisteredClockStarts a (physicalTraceRegisteredReferenceInputs A cost) extra) (N : ℕ) :
    ∀ᶠ j in atTop, cost (D.early.dyadicDepth j) ≤ (D.schedule N).band j :=
  physicalTrace_registered_reference_test_paid D N cost (fun _ _ h => h.2)

end Clock

end QG.Scalar.Fields
