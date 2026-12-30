import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Passing a derivative estimate to the limit using a uniform bound on differences. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : Set ℝ} (hV : IsOpen V)
    (f g : ℕ → ℝ → E) (F : ℝ → E) (a : ℕ → E) (A : E) {R : ℝ} (hR : 0 ≤ R)
    (ha : Tendsto a atTop (𝓝 A)) (hf : ∀ s ∈ V, Tendsto (fun n => f n s) atTop (𝓝 (F s)))
    (hd : ∀ n, ∀ s ∈ V, HasDerivAt (f n) (g n s) s)
    (hb : ∀ n, ∀ s ∈ V, ‖g n s‖ ≤ R * ‖a n‖)
    (hc : ∀ m n, ∀ s ∈ V, ‖g m s - g n s‖ ≤ R * ‖a m - a n‖) :
    ∀ s ∈ V, ∃ v : E, HasDerivAt F v s ∧ ‖v‖ ≤ R * ‖A‖ := by
  classical
  have hCauchy : UniformCauchySeqOn g atTop V := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    have hR' : 0 < R + 1 := add_pos_of_nonneg_of_pos hR zero_lt_one
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε / (R + 1)) (div_pos hε hR')
    refine ⟨N, fun m hm n hn s hs => ?_⟩
    rw [dist_eq_norm]
    calc
      ‖g m s - g n s‖ ≤ R * ‖a m - a n‖ := hc m n s hs
      _ ≤ (R + 1) * ‖a m - a n‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < ε := by
        rw [mul_comm, ← lt_div_iff₀ hR']
        simpa only [dist_eq_norm] using hN m hm n hn
  let G (s : ℝ) : E :=
    if hs : s ∈ V then (cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hs)).choose else 0
  have hG (s : ℝ) (hs : s ∈ V) : Tendsto (fun n => g n s) atTop (𝓝 (G s)) := by
    simpa only [G, dite_eq_left hs] using
      (cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hs)).choose_spec
  have hUniform := hCauchy.tendstoUniformlyOn_of_tendsto hG
  intro s hs
  exact ⟨G s, hasDerivAt_of_tendstoUniformlyOn hV hUniform (.of_forall hd) hf hs,
    le_of_tendsto_of_tendsto (hG s hs).norm (ha.norm.const_mul R) (.of_forall fun n => hb n s hs)⟩

end QG.Scalar.Measurements.Stations
