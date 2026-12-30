import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxStable
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxSchedule

/-! Common eventual bounds on projected label approximants at a finite frequency grid. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveBoxGrid {c : Constants} {L D M : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hM : 0 ≤ M) (H : ℝ) :
    ∃ U ≥ (0:ℝ), ∀ {S d : ℝ}, 1 ≤ S → ∀ (T : Finset ℤ) (P : ℤ → Prop)
    (f : ℤ → ℝ → Label → Label → ℂ) {x y : amplitudeSpace}, ‖x‖ ≤ L → ‖y‖ ≤ L →
    (∀ i, (∀ w z, ContinuousOn (fun r => f i r w z) (Ioo 0 d)) ∧
      (∀ r ∈ Ioo 0 d, ∀ w z u v, f i r (w-u) (z-v) = f i r w z - f i r u v) ∧
      ∀ r ∈ Ioo 0 d, ∀ w z, ‖f i r w z‖ ≤ D * (1+|(i:ℝ)|)^4 *
        (normAmp (amplitude c.hbar w) + normAmp (amplitude c.hbar z))) →
    (∀ i ∈ T, P i → H ≤ S+|(i:ℝ)| →
      ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo 0 d → ∀ η > (0:ℝ),
        ∃ w z : Label, ‖amplitudePoint (amplitude_valid c.quantum w) - x‖ ≤ η ∧
          ‖amplitudePoint (amplitude_valid c.quantum z) - y‖ ≤ η ∧
          ‖f i r w z‖ ≤ M/(S+|(i:ℝ)|)^15 + η) →
    ∀ {w z : ℕ → Label},
    Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 x) →
    Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (z j))) atTop (𝓝 y) →
    ∀ᶠ j in atTop, ∀ r ∈ Ioo (0:ℝ) d,
      (∀ i : ℤ, ‖f i r (w j) (z j)‖ ≤ U*(S+|(i:ℝ)|)^4) ∧
      ∀ i ∈ T, P i → ‖f i r (w j) (z j)‖ ≤ U/(S+|(i:ℝ)|)^15 := by
  let G := D * (2 * (L+1))
  have hG : 0 ≤ G := mul_nonneg hD (mul_nonneg (by norm_num) (add_nonneg hL zero_le_one))
  obtain ⟨U, hU, hSchedule⟩ := stationWaveBoxSchedule hG hM H
  refine ⟨U, hU, ?_⟩
  intro S d hS T P f x y hx hy hf hSharp w z hw hz
  have hNorm (a : Label) :
      normAmp (amplitude c.hbar a) = ‖amplitudePoint (amplitude_valid c.quantum a)‖ :=
    (ampLp_norm (amplitude_valid c.quantum a)).symm
  have hwSmall := hw.norm.eventually (eventually_lt_nhds (hx.trans_lt (lt_add_of_pos_right L zero_lt_one)))
  have hzSmall := hz.norm.eventually (eventually_lt_nhds (hy.trans_lt (lt_add_of_pos_right L zero_lt_one)))
  have hRough : ∀ᶠ j in atTop, ∀ i : ℤ, ∀ r ∈ Ioo (0:ℝ) d,
      ‖f i r (w j) (z j)‖ ≤ G * (1+|(i:ℝ)|)^4 := by
    filter_upwards [hwSmall, hzSmall] with j hwj hzj
    intro i r hr
    have hWSum : normAmp (amplitude c.hbar (w j)) + normAmp (amplitude c.hbar (z j)) ≤
        2 * (L+1) := by
      rw [hNorm, hNorm, two_mul]
      exact add_le_add hwj.le hzj.le
    calc
      _ ≤ D * (1+|(i:ℝ)|)^4 *
          (normAmp (amplitude c.hbar (w j)) + normAmp (amplitude c.hbar (z j))) :=
        (hf i).2.2 r hr (w j) (z j)
      _ ≤ D * (1+|(i:ℝ)|)^4 * (2 * (L+1)) :=
        mul_le_mul_of_nonneg_left hWSum (by positivity)
      _ = G * (1+|(i:ℝ)|)^4 := by
        dsimp only [G]
        rw [mul_right_comm]
  refine hSchedule hS T P (fun j i r => ‖f i r (w j) (z j)‖) hRough ?_
  intro i hi hP hH
  exact stationWaveBoxStable (c := c) (D := D * (1+|(i:ℝ)|)^4)
    (by positivity) (hf i).1 (hf i).2.1 (hf i).2.2 (hSharp i hi hP hH) hw hz

end QG.Scalar.Measurements.Stations
