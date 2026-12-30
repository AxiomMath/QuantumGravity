import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitClock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite flight bounds using the rate in mass-cubed units. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Interval Topology

namespace QG.Scalar.Microscopic.MainMassFlight

open private inverse_integrable rate_pos time_diff_eq from QG.Scalar.BlackHoles.Microscopic.Residence.ReciprocalMassFlight

/-- An upper bound on mass squared times the rate gives a lower bound
on the reciprocal travel time in the same finite flight. -/
theorem RateBand.travelTime_diff_cubic_lower {rate : ℝ → ℝ} {lo start b m A : ℝ}
    (flight : RateBand rate lo start) (hb : b ∈ Icc lo start) (hm : m ∈ Icc lo start)
    (hbm : b ≤ m) (hA : 0 < A) (hcap : ∀ z ∈ Icc b m, z ^ 2 * rate z ≤ A) :
    (m ^ 3 - b ^ 3) / (3 * A) ≤ travelTime rate start b - travelTime rate start m := by
  have hpoly : Continuous (fun z : ℝ => z ^ 2 / A) := (continuous_id.pow 2).div_const A
  have hint : (∫ z in b..m, z ^ 2 / A) = (m ^ 3 - b ^ 3) / (3 * A) := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  rw [time_diff_eq flight hb hm hbm, ← hint]
  refine intervalIntegral.integral_mono_on hbm (hpoly.intervalIntegrable b m)
    (inverse_integrable flight hb hm hbm) fun z hz => ?_
  have hr := rate_pos flight ⟨hb.1.trans hz.1, hz.2.trans hm.2⟩
  rw [inv_eq_one_div, div_le_div_iff₀ hA hr, one_mul]
  exact hcap z hz

/-- The elapsed time down to any lower buffered level includes the
comparison segment between the upper cutoff bound and the lower entry bound. -/
theorem RateBand.travelTime_cubic_lower {rate : ℝ → ℝ} {lo start cutoff b m A : ℝ}
    (flight : RateBand rate lo start) (hcut : lo ≤ cutoff) (hcb : cutoff ≤ b)
    (hbm : b ≤ m) (hms : m ≤ start) (hA : 0 < A)
    (hcap : ∀ z ∈ Icc b m, z ^ 2 * rate z ≤ A) :
    (m ^ 3 - b ^ 3) / (3 * A) ≤ travelTime rate start cutoff := by
  have hlo := (hcut.trans hcb)
  have hsub := flight.travelTime_diff_cubic_lower
    ⟨hlo, hbm.trans hms⟩ ⟨hlo.trans hbm, hms⟩ hbm hA hcap
  have hzero := (flight.travelTime_mem ⟨hlo.trans hbm, hms⟩).1
  have htime := flight.travelTime_strictAnti.antitoneOn
    ⟨hcut, hcb.trans (hbm.trans hms)⟩ ⟨hlo, hbm.trans hms⟩ hcb
  linarith only [hsub, hzero, htime]

/-- Strict interiority of the limiting time gives fixed positive mass
and upper rate margins for a finite segment comparison. -/
theorem exists_cubic_flight_margin {age entry alpha : ℝ} (hentry : 0 < entry)
    (hα : 0 < alpha) (hage : age < entry ^ 3 / (3 * alpha)) :
    ∃ b m A : ℝ, 0 < b ∧ b < m ∧ m < entry ∧ alpha < A ∧
      age < (m ^ 3 - b ^ 3) / (3 * A) := by
  let time : ℝ → ℝ := fun d => ((entry - d) ^ 3 - d ^ 3) / (3 * (alpha + d))
  have hc : ContinuousAt time 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [add_zero]
    positivity
  have h₀ : age < time 0 := by simpa [time] using hage
  have hnear := hc.eventually (Ioi_mem_nhds h₀)
  have hentry' : 0 < entry / 2 := by positivity
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioo 0 (entry / 2) ∧ age < time d :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hentry') (hnear.filter_mono nhdsWithin_le_nhds)
  obtain ⟨d, hd, htime⟩ := he.exists
  exact ⟨d, entry - d, alpha + d, hd.1, by linarith only [hd.2],
    by linarith only [hd.1], by linarith only [hd.1], htime⟩

end QG.Scalar.Microscopic.MainMassFlight
