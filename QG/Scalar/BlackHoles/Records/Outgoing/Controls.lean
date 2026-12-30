import QG.Canonical.BlackHoles.MaterialDomain
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Smooth controls and their transfer to the late material shell. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MaterialDomain MeasureTheory

private def intervalStep (a b : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private theorem intervalStep_spec {a b : ℝ} (hab : a < b) :
    step (intervalStep a b) a b := by
  have hden := sub_pos.mpr hab
  refine ⟨hab, fun n => Real.smoothTransition.contDiff.comp (by fun_prop),
    Real.smoothTransition.monotone.comp ?_, ?_, ?_⟩
  · intro s t hst
    exact div_le_div_of_nonneg_right (sub_le_sub_right hst _) hden.le
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hden.le)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hden).mpr (by simpa using sub_le_sub_right ht a))

private def localBump (c r : ℝ) (hr : 0 < r) : ContDiffBump c where
  rIn := r / 2
  rOut := r
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private theorem localBump_density (c r : ℝ) (hr : 0 < r) {a b : ℝ}
    (ha : a < c - r) (hb : c + r < b) :
    smoothDensity ((localBump c r hr).normed volume) a b := by
  let f := localBump c r hr
  refine ⟨fun _ => f.contDiff_normed, f.nonneg_normed, f.integral_normed, ?_⟩
  rw [f.tsupport_normed_eq]
  intro t ht
  have habs : |t - c| ≤ r := by
    simpa [f, localBump, Metric.mem_closedBall, Real.dist_eq] using ht
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

private def shellAverage : ℝ → ℝ :=
  (localBump 0 0.001 (by norm_num)).normed volume

private def returnDebit : ℝ → ℝ :=
  (localBump (1 / 2) (1 / 12) (by norm_num)).normed volume

private def fallDebit (t : ℝ) : ℝ :=
  1 - intervalStep 5 6 t

private theorem fallDebit_step : step (fun t => 1 - fallDebit t) 5 6 := by
  simpa [fallDebit] using intervalStep_spec (by norm_num : (5 : ℝ) < 6)

/-- Construct both applications' control profiles from the shared scalar choices. -/
def controls (centre width inner outer poweredScale idleWidth : ℝ)
    (hcentre : centre ∈ Set.Ioo 1.9694 1.9709) (hwidth : width ∈ Set.Ioo 0 0.002)
    (hinner : 1.98 < inner) (hio : inner < outer) (houter : outer < 2)
    (hpowered : 0 < poweredScale) (hidle : 0 < idleWidth) : Controls where
  centre := centre
  width := width
  inner := inner
  outer := outer
  keep := intervalStep inner outer
  bridge := intervalStep (1 / 3) (2 / 3)
  average := shellAverage
  shell := ⟨hwidth.1, hwidth.2, hcentre, hinner, hio, houter⟩
  switches := ⟨intervalStep_spec hio, intervalStep_spec (by norm_num)⟩
  averageLaw := ⟨localBump_density 0 0.001 (by norm_num) (by norm_num) (by norm_num),
    (localBump 0 0.001 (by norm_num)).normed_neg⟩
  debitFall := fallDebit
  debitReturn := returnDebit
  debit := ⟨fallDebit_step,
    localBump_density (1 / 2) (1 / 12) (by norm_num) (by norm_num) (by norm_num)⟩
  poweredScale := poweredScale
  poweredRamp := intervalStep 1 2
  powered := ⟨hpowered, intervalStep_spec (by norm_num)⟩
  idleWidth := idleWidth
  idleRamp := intervalStep 1 2
  idle := ⟨hidle, intervalStep_spec (by norm_num)⟩

/-- Positive dilation preserves smoothness and mass and scales both support endpoints. -/
theorem smoothDensity_scaled {p : ℝ → ℝ} {a b s : ℝ}
    (hp : smoothDensity p a b) (hs : 0 < s) :
    smoothDensity (fun t => p (t / s) / s) (a * s) (b * s) := by
  obtain ⟨hsmooth, hnonneg, hmass, hsupport⟩ := hp
  refine ⟨fun n => ((hsmooth n).comp (by fun_prop)).div_const _, fun t =>
    div_nonneg (hnonneg _) hs.le, ?_, ?_⟩
  · rw [integral_div, Measure.integral_comp_div, hmass, abs_of_pos hs, smul_eq_mul, mul_one,
      div_self hs.ne']
  · intro t ht
    have hsub : tsupport (fun u => p (u / s) / s) ⊆ tsupport (p ∘ fun u => u / s) :=
      tsupport_comp_subset (g := fun x : ℝ => x / s) (zero_div s) _
    have hts : t / s ∈ tsupport p :=
      tsupport_comp_subset_preimage (f := fun u => u / s) p (by fun_prop) (hsub ht)
    obtain ⟨ha, hb⟩ := hsupport hts
    exact ⟨(lt_div_iff₀ hs).mp ha, (div_lt_iff₀ hs).mp hb⟩

theorem average_scaled (C : Controls) {s : ℝ} (hs : 0 < s) :
    smoothDensity (fun t => C.average (t / s) / s) (-0.002 * s) (0.002 * s) ∧
      Function.Even (fun t => C.average (t / s) / s) := by
  refine ⟨smoothDensity_scaled C.averageLaw.1 hs, fun t => ?_⟩
  simp only [neg_div, C.averageLaw.2 (t / s)]

/-- Transfer shared controls and the independently supplied calibrated centre to a shell. -/
def shellOfControls {b : Radius} (C : Controls) (floor : ℝ) (hfloor : 0 < floor)
    (hcentre : ∃ P U : ℝ → ℝ, P 0 = 1 ∧ U 0 = 1 ∧ 2 * U 1 = P 1 + P 1 ^ (-7 : ℤ) ∧
      C.centre = b.b * P 1 ^ 2 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < P t ∧
        HasDerivWithinAt P (U t / (2 * b.b)) (Set.Icc 0 1) t ∧
        HasDerivWithinAt U (-3 * t ^ 2 / (2 * b.b * P t ^ 7)) (Set.Icc 0 1) t) :
    Late.Shell b where
  x := C.centre
  η := C.width
  data := ⟨C.shell.1, C.shell.2.1, C.shell.2.2.1, hcentre⟩
  floor := floor
  positive := hfloor
  avg t := C.average (t / floor) / floor
  weight := average_scaled C hfloor
  x₀ := C.inner
  x₁ := C.outer
  inner := C.shell.2.2.2
  keep := C.keep
  chip := C.switches.1
  β := C.bridge
  bridge := C.switches.2

theorem shellMatches {b : Radius} (C : Controls) (floor : ℝ) (hfloor : 0 < floor)
    (hcentre) : C.shellMatches (shellOfControls (b := b) C floor hfloor hcentre) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QG.Scalar.Records
