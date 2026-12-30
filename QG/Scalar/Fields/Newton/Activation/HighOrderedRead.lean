import QG.Scalar.Fields.Newton.Readings.HighReadSelected
import QG.Scalar.Fields.Newton.Activation.HighShellCurve
import QG.Scalar.Fields.Newton.Activation.HighReadingSupport
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedValue
import QG.Scalar.Fields.Newton.Readings.NewtonReadSmooth

/-! Fixed-order expansions of the five measurements at one selected edge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (scale trialProfiles)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open Scattering.RadialRegistration (base)
open private high_near_radius_top from QG.Scalar.Fields.Newton.Spin.HighRawSelected
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedAbsSine trialOrderedAbsCosine trialOrderedAbsDefect
  trialOrderedAbsSubtraction trialOrderedAbsLength trialOrderedLengthBound_nonneg
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def highOrderedSymbolCost (c : Constants) (a : ℝ) (j : ℕ)
    (g : ℝ × ℝ × ℝ → ℝ) (B : ℝ) (p : ℕ) : ℝ :=
  highReadStagePrice c (g ∘ newtonOrderedPoint) ((j + 1 : ℝ)^7 * (1/c.mass)) (4*a) B j p

/-- The stage pays for every ordered reading at either edge. The price depends
on the stage height and the common reading bounds. -/
def highOrderedReadCost (c : Constants) (a : ℝ) (bits : ℕ → ℕ) (j p : ℕ) : ℝ :=
  let height := trialOrderedHeight (bits j)
  let price g B := |highOrderedSymbolCost c a j g B p|
  max (price (trialOrderedSineSymbol a) 1)
    (max (price (trialOrderedCosineSymbol a) 1)
      (max (price (trialOrderedDefectSymbol a height) 1)
        (max (price (trialOrderedSubtractionSymbol a) 1)
          (price (trialOrderedLengthSymbol a height) (trialOrderedLengthBound height a)))))

/-- All five ordered readings on the selected edge have high expansions on the
same shell curve, at the height used by the installed physical word. -/
theorem high_ordered_read {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
    (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp} {I : Set ℝ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highOrderedReadCost c S.blocks.a bits) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hI : IsCompact I) (hCurve : HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y) (q : ℝ) :
    let j n := S.design.windows.stage (scale (i n))
    let height j := trialOrderedHeight (bits j)
    let test (g : ℕ → ℝ × ℝ × ℝ → ℝ) (B : ℕ → ℝ) :=
      HighJet c I L y
        (fun n => trialOrderedRead (base c) trialProfiles (j n) q (scale (i n)) (height (j n))
          (g (j n)) (B (j n)))
        (fun n f => g (j n) (newtonOrderedCenter c trialProfiles (j n) q (scale (i n)) (height (j n)) f (L n)))
    test (fun _ => trialOrderedSineSymbol S.blocks.a) 1 ∧
    test (fun _ => trialOrderedCosineSymbol S.blocks.a) 1 ∧
    test (fun k => trialOrderedDefectSymbol S.blocks.a (height k)) 1 ∧
    test (fun _ => trialOrderedSubtractionSymbol S.blocks.a) 1 ∧
    test (fun k => trialOrderedLengthSymbol S.blocks.a (height k))
      (fun k => trialOrderedLengthBound (height k) S.blocks.a) := by
  intro j height test
  let a := S.blocks.a
  let r n := scale (i n)
  let w n := newtonOrderedLeg c trialProfiles (j n) q (r n) (height (j n))
  let K n := (j n + 1 : ℝ)^7 * (1/c.mass)
  have ha : 0 < a := S.blocks.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hκ : 0 ≤ 1/c.mass := by positivity
  have hPay (p : ℕ) : subpower atTop (Real.log ∘ L)
      (fun n => highOrderedReadCost c a bits (j n) p) 0 :=
    high_stage_price windows hRate hL (high_near_radius_top hL hNear) (hNear.mono fun _ hn => hn.band.2) p
  have hw n := newtonOrderedLeg_measurable c trialProfiles (j n) q (r n) (height (j n))
  have hW n := abs_newtonOrderedLeg_le c trialProfiles (j n) q (r n) (height (j n))
  have hCentre : ∀ᶠ n in atTop, 0 < r n ∧ L n / r n * (1/c.mass) ≤ K n ∧
      ∀ s ∈ I, ‖fun t => newtonReading (toAmp c (y n s)) (L n) (r n) (w n t)‖ ≤ 4*a := by
    filter_upwards [hCurve.date, hNear, high_raw_selected_valid S trial hL hNear,
      hL.eventually_gt_atTop 0] with n hDate hn hValid hl
    have hr : 0 < r n := zero_lt_one.trans_le hValid.2.2.2.2
    refine ⟨hr, mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr hn.reciprocal) hκ, ?_⟩
    intro s _
    obtain ⟨hX, _, _, hEnergy⟩ := hDate.energy s
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*a)).2 fun t => ?_
    rw [Real.norm_eq_abs]
    refine (newton_reading_bound (amplitude_norm_of_order hX).1 hl hr (hw n t) (hW n t)).trans ?_
    calc
      _ = (L n * normAmp (toEnergy c (toAmp c (y n s)))^2) * (1/(c.mass*r n)) := by ring
      _ ≤ (2*(c.mass*a)*r n) * (1/(c.mass*r n)) := mul_le_mul_of_nonneg_right hEnergy (by positivity)
      _ = 2*a := by field_simp
      _ ≤ 4*a := by linarith
  have hHeight (k : ℕ) : 0 < height k := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hTest (g : ℕ → ℝ × ℝ × ℝ → ℝ) (B : ℕ → ℝ)
      (hg : ∀ k, ContDiff ℝ ∞ (g k ∘ newtonOrderedPoint)) (hMeas : ∀ k, Measurable (g k))
      (hB : ∀ k, 0 ≤ B k)
      (hBound : ∀ (k : ℕ) (r' : ℝ), 0 < r' → ∀ m (v : Shell m),
        |g k ((trialOrderedMeasurement (c := c) trialProfiles k q r' (height k)).value m v)| ≤ B k)
      (hPrice : ∀ k p, |highOrderedSymbolCost c a k (g k) (B k) p| ≤ highOrderedReadCost c a bits k p) :
      test g B := by
    have hSymbolPay (p : ℕ) : subpower atTop (Real.log ∘ L)
        (fun n => highReadStagePrice c (g (j n) ∘ newtonOrderedPoint) (K n) (4*a) (B (j n)) (j n) p) 0 := by
      intro ξ hξ
      exact (hPay p ξ hξ).mono fun n hn => (hPrice (j n) p).trans ((le_abs_self _).trans hn)
    refine high_read_selected (r := r) (κ := fun _ => 1/c.mass) (w := w) hI hL hSymbolPay
      hCurve.radius ?_ ?_
    · filter_upwards [(S.design.windows.unbounded.comp (high_near_radius_top hL hNear)).eventually_ge_atTop 3,
        hL.eventually_gt_atTop 0, hCentre] with n hj hl hn
      exact high_ordered_split c trialProfiles hj q hl hn.1 (hHeight (j n))
    filter_upwards [hCurve.date, hCentre] with n hDate hn
    obtain ⟨hr, hK, hNorm⟩ := hn
    have hMeasure := hMeas (j n)
    have hEnd := hBound (j n) (r n) hr
    refine ⟨hr, hκ, hK, by positivity, hB (j n), ?_, hg (j n), ?_, ?_, hw n, hW n,
      fun s => (hDate.smooth s).2, hDate.weighted, hDate.continuous.continuousOn,
      fun m => (hDate.labels m).continuousOn, hNorm⟩
    · exact trialOrderedRead_norm (base c) trialProfiles (j n) q (r n) (height (j n)) hMeasure (hB (j n))
    · intro m v
      simpa only [trialOrderedMeasurement_eq_newtonOrderedPoint, Function.comp_apply] using hEnd m v
    · intro z m
      filter_upwards [trialOrderedRead_wave (base c) trialProfiles (j n) q (r n) (height (j n))
        hMeasure (hB (j n)) hEnd m z] with v hv
      rw [trialOrderedMeasurement_eq_newtonOrderedPoint] at hv
      exact hv
  refine ⟨hTest _ _ (fun _ => newton_ordered_sine_smooth a) (fun _ => trialOrderedSineSymbol_measurable a)
      (fun _ => zero_le_one) (fun _ _ _ _ _ => trialOrderedAbsSine a _) ?_,
    hTest _ _ (fun _ => newton_ordered_cosine_smooth a) (fun _ => trialOrderedCosineSymbol_measurable a)
      (fun _ => zero_le_one) (fun _ _ _ _ _ => trialOrderedAbsCosine a _) ?_,
    hTest _ _ (fun k => newton_ordered_defect_smooth a (height k))
      (fun k => trialOrderedDefectSymbol_measurable a (height k)) (fun _ => zero_le_one)
      (fun k _ _ _ _ => trialOrderedAbsDefect (height k) a _) ?_,
    hTest _ _ (fun _ => newton_ordered_subtraction_smooth a) (fun _ => trialOrderedSubtractionSymbol_measurable a)
      (fun _ => zero_le_one) (fun _ _ _ _ _ => trialOrderedAbsSubtraction a _) ?_,
    hTest _ _ (fun k => newton_ordered_length_smooth ha (hHeight k))
      (fun k => trialOrderedLengthSymbol_measurable a (height k))
      (fun k => trialOrderedLengthBound_nonneg (height k) a ha)
      (fun k r' hr => trialOrderedAbsLength trialProfiles k q r' (height k) a ha hr) ?_⟩
  · intro k p
    exact le_max_left _ _
  · intro k p
    exact (le_max_left _ _).trans (le_max_right _ _)
  · intro k p
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro k p
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro k p
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))

end QG.Scalar.Fields
