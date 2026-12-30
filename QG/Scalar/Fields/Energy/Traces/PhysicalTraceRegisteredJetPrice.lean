import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetEstimate
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeFitSymbol
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarRegisteredThrough
import QG.Scalar.Integration.Operations.RegisteredRegularAccuracy

/-! Fixed-order prices for the complementary jet on the selected stage. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open QG.Scalar.Integration QG.Canonical.ClockMargins
open ScalarModel.BH (Schedule r active)
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow tubeRatio_subpower_sum from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option maxHeartbeats 4000000

variable {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}

/-- The registered scalar stage retains the literal exterior probe count and its
weighted price. -/
private theorem registeredJet_probe_prices (V : RegisteredFractionInstallation a s)
    {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F) :
    (subpower atTop r (fun j => registeredTraceProbePrice (nativeRadialScalarStage (V.stage j))) 0) ∧
      subpower atTop r (fun j => ((nativeRadialScalarStage (V.stage j)).count : ℝ)) 0 := by
  refine ⟨B.profileSlow, tubeRatio_subpower_of_paid_le B.profileSlow (.of_forall fun j => ?_)⟩
  exact ⟨Nat.cast_nonneg _, (registeredTraceProbePrice_bound (V.stage j)).1⟩

/-- The actual Lebesgue volume of the translation ball at the selected band has
subpower growth. -/
private theorem registeredJet_volume (s : Schedule) :
    subpower atTop r (fun j => (volume : Measure Space3).real (closedBall 0 (s.band j))) 0 := by
  have hBand := s.slow s.band (by simp)
  have hVolume : (fun j => (volume : Measure Space3).real (closedBall 0 (s.band j))) =
      (fun j => s.band j ^ 3 * (Real.pi * 4 / 3)) := by
    funext j
    simp [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hBand.2.2 j).le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  rw [hVolume]
  exact tubeRatio_subpower_mul (tubeRatio_subpower_pow hBand.2.1 3) (tubeRatio_subpower_const _)

/-- The literal jet transfer price uses the paid registered probe bank and
adds only fixed powers of the bandwidth, radius and local derivative prices. -/
theorem physicalTrace_registered_jet_price_subpower (V : RegisteredFractionInstallation a s)
    {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F)
    {M C₁ C₂ : ℕ → ℝ} (hM : subpower atTop r M 0) (h₁ : subpower atTop r C₁ 0)
    (h₂ : subpower atTop r C₂ 0) :
    subpower atTop r (fun j => physicalTrace_installedJetPrice
      (nativeRadialScalarStage (V.stage j)) (M j) (C₁ j) (C₂ j)) 0 := by
  obtain ⟨hProbe, hCount⟩ := registeredJet_probe_prices V B
  have hBand := (s.slow s.band (by simp)).2.1
  have hBandAbs : subpower atTop r (fun j => |s.band j|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hBand ε hε
  let C (j : ℕ) := 2 * ((nativeRadialScalarStage (V.stage j)).count : ℝ) *
    registeredTraceProbePrice (nativeRadialScalarStage (V.stage j)) ^ 2
  have hC : subpower atTop r C 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hCount)
      (tubeRatio_subpower_pow hProbe 2)
  have hB₀ := tubeRatio_subpower_mul (tubeRatio_subpower_pow hC 2) (tubeRatio_subpower_pow hM 4)
  have hB₁ := tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const 4)
    (tubeRatio_subpower_pow hC 2)) (tubeRatio_subpower_pow hM 3)
  have hSlope := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) h₁
  exact tubeRatio_subpower_mul (registeredJet_volume s)
    (tubeRatio_subpower_add (tubeRatio_subpower_mul hB₀ hSlope)
      (tubeRatio_subpower_mul (tubeRatio_subpower_add (tubeRatio_subpower_mul hSlope hB₁)
        (tubeRatio_subpower_mul hB₀ (tubeRatio_subpower_mul h₂ (tubeRatio_subpower_const 3)))) hBandAbs))

/-- The fitted scalar contribution to the local correction has the actual
fixed-order price of the registered collar, including its free term. -/
theorem physicalTrace_registered_fit_price_subpower (V : RegisteredFractionInstallation a s)
    {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F)
    {M : ℕ → ℝ} (hM : subpower atTop r M 0) :
    subpower atTop r (fun j => physicalTraceNativeFitPrice (V.stage j) (B.price j) (M j)) 0 := by
  obtain ⟨hProbe, hCount⟩ := registeredJet_probe_prices V B
  have hM' := tubeRatio_subpower_add (tubeRatio_subpower_const 1) hM
  have hSum : subpower atTop r (fun j => ∑ k ∈ Finset.range 4, |B.price j k| * (2 : ℝ)^k) 0 := by
    apply tubeRatio_subpower_sum
    intro k _
    refine tubeRatio_subpower_mul ?_ (tubeRatio_subpower_const _)
    intro ε hε
    simpa only [abs_abs] using B.slow k ε hε
  exact tubeRatio_subpower_add (tubeRatio_subpower_mul (tubeRatio_subpower_const 8)
    (tubeRatio_subpower_pow hM' 2))
    (tubeRatio_subpower_mul (tubeRatio_subpower_pow
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hCount) 2)
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_mul
        (tubeRatio_subpower_const 4096) (tubeRatio_subpower_mul
          (tubeRatio_subpower_const ((2 * Real.pi) ^ (3 : ℕ)))
          (tubeRatio_subpower_pow hProbe 4))) hSum) (tubeRatio_subpower_pow hM' 4)))

variable {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}

/-- One extra inverse dyad power from the earlier mesh selection pays any subpower
fixed-order stage price. The infrared term retains its logarithm. -/
theorem physicalTrace_registered_jet_two_scales (D : RegisteredClockStarts a A extra)
    (N n : ℕ) {price : ℕ → ℝ} (hPrice : subpower atTop r price 0) :
    let b := (D.schedule N).band
    let m := (D.schedule N).m
    let mEarly := D.early.dyadicDepth
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      price j * ((1 + (m j : ℝ) * Real.log (r j)) / r j ^ m j) ≤
        2 * (4 : ℝ)^n * (R^n)⁻¹ ∧
      price j * (b j ^ (mEarly j ^ 2))⁻¹ ≤ (4 : ℝ)^n * (R^n)⁻¹ := by
  intro b m mEarly
  have hPaid : ∀ᶠ j in atTop, price j ≤ r j ^ (1 : ℕ) := by
    simpa only [zero_add, Real.rpow_one, pow_one] using
      (hPrice 1 zero_lt_one).mono (fun _ h => (le_abs_self _).trans h)
  let s := D.schedule N
  have hOrder := s.slow (fun j => (s.m j : ℝ)) (by simp)
  have hLow : ∀ᶠ j in atTop, price j * ((1 + (m j : ℝ) * Real.log (r j)) / r j ^ m j) ≤
      2 * (r j ^ n)⁻¹ := by
    filter_upwards [hPaid, hOrder.1.eventually_ge_atTop ((1 + n + 2 : ℕ) : ℝ),
      hOrder.2.1 1 zero_lt_one] with j hp hm hSmall
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hr₀ : 0 < r j := zero_lt_one.trans_le hr
    have hm' : 1 + n + 2 ≤ m j := Nat.cast_le.mp hm
    change |(m j : ℝ)| ≤ r j ^ ((0 : ℝ) + 1) at hSmall
    have hm₀ : (0 : ℝ) ≤ (m j : ℝ) := Nat.cast_nonneg _
    have hm₁ : (m j : ℝ) ≤ r j := by
      simpa only [zero_add, Real.rpow_one, abs_of_nonneg hm₀] using hSmall
    have hlog₀ := Real.log_nonneg hr
    have hlog : Real.log (r j) ≤ r j :=
      (Real.log_le_sub_one_of_pos hr₀).trans (by linarith)
    have hnum : 1 + (m j : ℝ) * Real.log (r j) ≤ 2 * r j ^ 2 := by
      have h := mul_le_mul hm₁ hlog hlog₀ hr₀.le
      have hSq : 1 ≤ r j ^ 2 := one_le_pow₀ hr
      nlinarith
    have hden : r j ^ (1 + n + 2) ≤ r j ^ m j := pow_le_pow_right₀ hr hm'
    have hLowNonneg : 0 ≤ (1 + (m j : ℝ) * Real.log (r j)) / r j ^ m j := by positivity
    calc
      _ ≤ r j ^ 1 * ((2 * r j ^ 2) / r j ^ m j) :=
        (mul_le_mul_of_nonneg_right hp hLowNonneg).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity))
      _ ≤ r j ^ 1 * ((2 * r j ^ 2) / r j ^ (1 + n + 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
          (by positivity)
      _ = _ := by rw [pow_add, pow_add, pow_one]; field_simp
  have hStage : ∀ᶠ j in atTop, price j * (b j ^ (mEarly j ^ 2))⁻¹ ≤ (r j ^ n)⁻¹ := by
    filter_upwards [hPaid, (D.regular_accuracy N (1 + n)).1] with j hP hA
    have hR : 0 < r j := by unfold r; positivity
    have hB : 0 < b j := (s.slow s.band (by simp)).2.2 j
    refine (mul_le_mul hP hA (inv_nonneg.mpr (pow_nonneg hB.le _)) (pow_nonneg hR.le _)).trans_eq ?_
    rw [pow_one, pow_add, pow_one, mul_inv_rev, ← mul_assoc, mul_comm (r j) (r j ^ n)⁻¹,
      mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]
  have hOverlap := eventually_active_stage_of_eventually
    (p := fun j _ =>
      price j * ((1 + (m j : ℝ) * Real.log (r j)) / r j ^ m j) ≤ 2 * (r j ^ n)⁻¹ ∧
      price j * (b j ^ (mEarly j ^ 2))⁻¹ ≤ (r j ^ n)⁻¹)
    ((hLow.and hStage).mono fun _ h _ _ => h)
  filter_upwards [hOverlap, eventually_gt_atTop (0 : ℝ)] with R hR hPos j hj
  have hRadius : (r j ^ n)⁻¹ ≤ (4 : ℝ)^n * (R^n)⁻¹ := by
    calc
      _ ≤ ((R / 4) ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hj.1 n)
      _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]
  have hLowRadius : 2 * (r j ^ n)⁻¹ ≤ 2 * (4 : ℝ)^n * (R^n)⁻¹ := by
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hRadius (show (0 : ℝ) ≤ 2 by norm_num))
  exact ⟨(hR j hj).1.trans hLowRadius, (hR j hj).2.trans hRadius⟩

end QG.Scalar.Fields
