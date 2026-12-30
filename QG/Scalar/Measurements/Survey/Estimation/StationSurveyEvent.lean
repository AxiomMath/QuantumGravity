import QG.Scalar.Measurements.Survey.Estimation.StationSurveyCopies
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! One common calibration sample size for a measurable success event. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- An open ball contained in the requested neighbourhood gives the
measurable event, even when the neighbourhood itself is only a set. -/
theorem stationSurveyEvent {ι : Type} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hint : ∀ i, Integrable id (μ i))
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 (fun i => ∫ x, x ∂μ i))
    {δ : ℝ} (hδ : 0 < δ) :
    let ν := Measure.infinitePi (fun j : ι × ℕ => μ j.1)
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (ι × ℕ → ℝ), MeasurableSet E ∧ ν.real Eᶜ ≤ δ ∧
      ∀ ω ∈ E, (fun i : ι => (∑ k ∈ Finset.range n, ω (i,k)) / n) ∈ U := by
  intro ν
  let mean (i : ι) := ∫ x, x ∂μ i
  let average (n : ℕ) (ω : ι × ℕ → ℝ) (i : ι) := (∑ k ∈ Finset.range n, ω (i,k)) / n
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hU
  have hMeasurable (n : ℕ) : Measurable (average n) :=
    measurable_pi_iff.mpr fun i =>
      (Finset.measurable_sum _ (fun k _ => measurable_pi_apply (i,k))).div_const _
  have hLimit : TendstoInMeasure ν average atTop (fun _ => mean) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hMeasurable n).aestronglyMeasurable)
      (stationSurveyCopies μ hint)
  have hBad := tendstoInMeasure_iff_measureReal_dist.mp hLimit r hr
  have hSmall : ∀ᶠ n in atTop, ν.real {ω | r ≤ dist (average n ω) mean} < δ :=
    hBad.eventually (gt_mem_nhds hδ)
  filter_upwards [hSmall] with n hn
  let E := average n ⁻¹' Metric.ball mean r
  have hCompl : Eᶜ = {ω | r ≤ dist (average n ω) mean} := by
    ext ω
    simp [E, Metric.mem_ball, not_lt]
  refine ⟨E, (hMeasurable n) Metric.isOpen_ball.measurableSet, ?_, fun ω hω => hBall hω⟩
  rw [hCompl]
  exact hn.le

end QG.Scalar.Measurements.Stations
