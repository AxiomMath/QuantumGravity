import QG.Scalar.Measurements.Survey.Estimation.StationSurveyFailure
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyBound
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyLevels

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
    {e : Canonical.Background x} {χ : Test} {H : Harmonics} {b : ℝ}
    {P : Prior e χ b H}

/-- Average the original occupied-state calibration cost over the empirical law. -/
theorem StationSurveyLevels.joint {U : Network w S P} (levels : StationSurveyLevels U)
    {k : ℝ} (hk : 0 < k) :
    ∃ D ≥ (0:ℝ), ∀ n, let u := (U.N n : ℝ)^(-4:ℤ)
      0 < u ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {E : Set Ω}, MeasurableSet E →
        μ.real Eᶜ * D^2 ≤ u^2 → ∀ g : Ω → ℝ, Measurable g → (∀ ω, k ≤ g ω) →
        (∀ ω ∈ E, c.G/2 ≤ g ω ∧ |g ω - c.G| ≤ u) →
        ∀ L l d β ρ σ, let A := U.system n L l
          let T := A.pilot d
          let cost := fun ω =>
            T.rms σ (fun y => y.val.1/(Real.pi*g ω) - β.val.1/(Real.pi*c.G))
          Reduced (atPilot T (A.write β)) ρ σ →
            Integrable (fun ω => (cost ω)^2) μ ∧
            Real.sqrt (∫ ω, (cost ω)^2 ∂μ) ≤ (U.C+1)*u := by
  obtain ⟨D, hD, costBound⟩ := stationSurveyBound P hk
  have hC : 0 ≤ U.C := zero_le_one.trans U.large.1
  refine ⟨D, hD, ?_⟩
  intro n u
  have hRows : 0 < ((U.k n).rows : ℝ) := Nat.cast_pos.mpr (U.k n).usable.2.2.1
  have hCN : 0 < U.C * (U.N n : ℝ) := hRows.trans_le (U.count n).1.2.1
  have hN : 0 < (U.N n : ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC hn)) hCN
  have hu : 0 < u := zpow_pos hN _
  refine ⟨hu, ?_⟩
  intro Ω _ μ _ E hE bad g hg floor good L l d β ρ σ A T cost hσ
  obtain ⟨measurableCost, uniformCost⟩ := costBound T σ β
  have accuracy := (levels.reached n L l d β ρ σ hσ).2.1
  refine stationSurveyFailure (f := cost) hE (measurableCost.comp hg) ?_ hu.le hC hD ?_ ?_ bad
  · intro ω
    exact Real.sqrt_nonneg _
  · intro ω
    exact uniformCost (g ω) (floor ω)
  · intro ω hω
    exact accuracy.2 (g ω) (good ω hω).1 (good ω hω).2

end QG.Scalar.Measurements.Stations
