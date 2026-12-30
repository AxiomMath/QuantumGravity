import QG.Scalar.Measurements.Stations.Waves.StationWaveCurlLimit
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentScore

/-! Uniform angular approximation in values and an almost-everywhere radial limit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

/-- A smooth comparison may be chosen at each accuracy. The label
sequence itself needs only a uniform error in values on the unit sphere. -/
def StationWaveMomentApprox (v : ℕ → Axis → Space3 → ℂ) (R M : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∀ᶠ j in atTop, ∃ w : Axis → Space3 → ℂ,
    StationWaveMomentJets w R (M+η) ∧ ∀ i, ∀ a : Angle, ‖v j i a.val - w i a.val‖ ≤ η

theorem stationWaveMomentLimit (c : Constants) {b : ℝ} (hb : 0 < b) (l : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ m : ModeIndex, m.type = .odd → ∀ {R M : ℝ}, 1 ≤ R → 0 ≤ M →
    ∀ {x : Radial} {y : ℕ → Radial}, Tendsto y atTop (𝓝 x) →
    ∀ {v : ℕ → ℝ → Axis → Space3 → ℂ},
    (∀ j, ∀ r ∈ Ioo 0 b, ∀ i, Continuous (v j r i)) →
    (∀ j, ⇑(y j) =ᵐ[volume] (Ioo (0:ℝ) b).indicator
      (fun r => (Real.sqrt l)⁻¹ • stationWaveMomentScore c m (v j r))) →
    (∀ᵐ r ∂volume, r ∈ Ioo 0 b → StationWaveMomentApprox (fun j => v j r) R M) →
    ‖x‖ ≤ D * M / (R+(m.degree:ℝ))^15 := by
  obtain ⟨K,hK,price⟩ := stationWaveMomentScore_bound c
  let T := (Real.sqrt l)⁻¹
  have hT : 0 ≤ T := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨Real.sqrt b * T * K, by positivity, ?_⟩
  intro m hm R M hR hM x y hy v hc he tests
  obtain ⟨C,hC,err⟩ := stationWaveMomentScore_error c m hm
  let X := K / (R+(m.degree:ℝ))^15
  have hX : 0 ≤ X := by
    have := zero_le_one.trans hR
    unfold X
    positivity
  refine le_trans (stationWaveCurlLimit hb (show 0 ≤ T*(X*M) by positivity) hy ?_ ?_) ?_
  · intro j
    filter_upwards [he j] with r hr hOut
    rw [hr, indicator_of_notMem (fun h => hOut (Ioo_subset_Ioc_self h))]
  · filter_upwards [ae_all_iff.mpr he, tests, Measure.ae_ne (volume : Measure ℝ) b]
      with r read test hne
    intro hr ε hε
    have hr' : r ∈ Ioo (0:ℝ) b := ⟨hr.1,lt_of_le_of_ne hr.2 hne⟩
    let η := ε / (1+T*(X+C))
    have hp : 0 < 1+T*(X+C) := by positivity
    have hη : 0 < η := div_pos hε hp
    have hCost : T*(X+C)*η ≤ ε := by
      unfold η
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hp).mpr
      nlinarith only [hε]
    filter_upwards [test hr' η hη] with j hj
    obtain ⟨w,hw,close⟩ := hj
    rw [read j,indicator_of_mem hr',norm_smul,Real.norm_of_nonneg hT]
    have hcomp : ‖stationWaveMomentScore c m (v j r)‖ ≤ C*η + X*(M+η) :=
      (norm_le_norm_sub_add _ (stationWaveMomentScore c m w)).trans
        (add_le_add (err (hc j r hr') (fun i => (hw.1 i).continuous) hη.le close)
          (price hR (add_nonneg hM hη.le) hw m hm))
    refine (mul_le_mul_of_nonneg_left hcomp hT).trans ?_
    calc
      T * (C*η + X*(M+η)) = T*(X*M) + T*(X+C)*η := by ring
      _ ≤ _ := add_le_add_right hCost _
  · unfold X
    exact le_of_eq (by ring)

end QG.Scalar.Measurements.Stations
