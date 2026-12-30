import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationSurveyFailure {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    {u C D : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (bound : ∀ ω, f ω ≤ D) (good : ∀ ω ∈ E, f ω ≤ C*u)
    (bad : μ.real Eᶜ * D^2 ≤ u^2) :
    Integrable (fun ω => (f ω)^2) μ ∧
      Real.sqrt (∫ ω, (f ω)^2 ∂μ) ≤ (C+1)*u := by
  have hInt : Integrable (fun ω => (f ω)^2) μ := by
    refine (integrable_const (μ := μ) (D^2)).mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg (f ω))]
    exact (sq_le_sq₀ (hn ω) hd).mpr (bound ω)
  have setBound {s : Set Ω} (hs : MeasurableSet s) {a : ℝ}
      (ha : ∀ ω ∈ s, f ω ≤ a) :
      (∫ ω in s, (f ω)^2 ∂μ) ≤ μ.real s * a^2 := by
    calc
      (∫ ω in s, (f ω)^2 ∂μ) ≤ ∫ _ in s, a^2 ∂μ :=
        setIntegral_mono_on hInt.integrableOn (integrable_const (a^2)) hs
          (fun ω hω => pow_le_pow_left₀ (hn ω) (ha ω hω) 2)
      _ = μ.real s * a^2 := by rw [setIntegral_const, smul_eq_mul]
  have goodIntegral : (∫ ω in E, (f ω)^2 ∂μ) ≤ (C*u)^2 := by
    calc
      (∫ ω in E, (f ω)^2 ∂μ) ≤ μ.real E * (C*u)^2 := setBound hE good
      _ ≤ 1 * (C*u)^2 := mul_le_mul_of_nonneg_right measureReal_le_one (sq_nonneg _)
      _ = (C*u)^2 := one_mul _
  have badIntegral : (∫ ω in Eᶜ, (f ω)^2 ∂μ) ≤ u^2 :=
    (setBound hE.compl (fun ω _ => bound ω)).trans bad
  refine ⟨hInt, Real.sqrt_le_iff.mpr ⟨mul_nonneg (add_nonneg hc zero_le_one) hu, ?_⟩⟩
  calc
    (∫ ω, (f ω)^2 ∂μ) =
        (∫ ω in E, (f ω)^2 ∂μ) + (∫ ω in Eᶜ, (f ω)^2 ∂μ) :=
      (integral_add_compl hE hInt).symm
    _ ≤ (C*u)^2 + u^2 := add_le_add goodIntegral badIntegral
    _ ≤ ((C+1)*u)^2 := by
      nlinarith only [mul_nonneg (mul_nonneg hc hu) hu]

end QG.Scalar.Measurements.Stations
