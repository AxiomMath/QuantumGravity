import QG.Scalar.Measurements.Stations.Waves.StationWaveCurlLimit

/-! The radial L² limit bound for the normalized wave average. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveAverageLimit {b l : ℝ} (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D ≥ (0:ℝ), ∀ {M R : ℝ}, 0 ≤ M → 1 ≤ R →
    ∀ {x : Radial} {y : ℕ → Radial}, Tendsto y atTop (𝓝 x) →
    ∀ {v : ℕ → ℝ → ℂ},
      (∀ j, ⇑(y j) =ᵐ[volume] (Ioo (0:ℝ) b).indicator
        (fun r => (Real.sqrt l)⁻¹ • v j r)) →
      (∀ η > (0:ℝ), ∀ᶠ j in atTop, ∀ r ∈ Ioo 0 b,
        ‖v j r‖ ≤ C * (M+η) / R^15) → ‖x‖ ≤ D * M / R^15 := by
  let T := (Real.sqrt l)⁻¹
  have hT : 0 ≤ T := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨Real.sqrt b * T * C, by positivity, ?_⟩
  intro M R hM hR x y hy v read bound
  let S := T * C / R^15
  have hS : 0 ≤ S := div_nonneg (mul_nonneg hT hC) (pow_nonneg (zero_le_one.trans hR) _)
  refine (stationWaveCurlLimit hb (mul_nonneg hS hM) hy ?_ ?_).trans ?_
  · intro j
    filter_upwards [read j] with r hr hOut
    rw [hr, indicator_of_notMem (fun h => hOut (Ioo_subset_Ioc_self h))]
  · filter_upwards [ae_all_iff.mpr read, Measure.ae_ne (volume : Measure ℝ) b] with r hr hne
    intro hInside ε hε
    have hr' : r ∈ Ioo (0:ℝ) b := ⟨hInside.1, lt_of_le_of_ne hInside.2 hne⟩
    let η := ε / (1 + S)
    have hDenom : 0 < 1 + S := by positivity
    have hη : 0 < η := div_pos hε hDenom
    have hError : S * η ≤ ε := by
      unfold η
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hDenom).mpr
      nlinarith only [hε]
    filter_upwards [bound η hη] with j hj
    rw [hr j, indicator_of_mem hr', norm_smul, Real.norm_of_nonneg hT]
    calc
      T * ‖v j r‖ ≤ T * (C * (M + η) / R^15) := mul_le_mul_of_nonneg_left (hj r hr') hT
      _ = S * M + S * η := by
        unfold S
        ring
      _ ≤ S * M + ε := add_le_add_right hError _
  · unfold S
    exact le_of_eq (by ring)

end QG.Scalar.Measurements.Stations
