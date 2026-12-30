import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns

/-! A subpower graph bound at a fixed order of a joint column. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The norm of the graph value at a fixed order is a subpower price. -/
theorem JointColumn.price {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {v : ℕ → H.E}
    (h : JointColumn E L v) (hL : Tendsto L atTop atTop) (m : ℕ) :
    ∃ A : ℕ → ℝ, subpower atTop L A 0 ∧ ∀ᶠ n in atTop, 0 ≤ A n ∧ E.graphBound m (v n) (A n) := by
  classical
  let G (n : ℕ) := ∃ w, Graph (E.power m) (v n) w
  let w (n : ℕ) : H.E := if hn : G n then hn.choose else 0
  have hGraph {n : ℕ} (hn : G n) : Graph (E.power m) (v n) (w n) := by
    simpa only [w, dite_eq_left hn] using hn.choose_spec
  refine ⟨fun n => ‖w n‖, ?_, ?_⟩
  · intro ε hε
    have hHalf := half_pos hε
    obtain ⟨C, _, hC⟩ := h m (ε / 2) hHalf
    filter_upwards [hC, hL.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop hHalf).comp hL).eventually_ge_atTop C] with n hn hPos hLarge
    obtain ⟨z, hz, hNorm⟩ := hn
    rw [abs_of_nonneg (norm_nonneg _), zero_add, graphUnique (hGraph ⟨z, hz⟩) hz]
    calc
      ‖z‖ ≤ C * L n ^ (ε / 2) := hNorm
      _ ≤ L n ^ (ε / 2) * L n ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hPos.le _)
      _ = L n ^ ε := by rw [← Real.rpow_add hPos, add_halves]
  · obtain ⟨C, _, hC⟩ := h m 1 zero_lt_one
    filter_upwards [hC] with n hn
    obtain ⟨z, hz, _⟩ := hn
    exact ⟨norm_nonneg _, w n, hGraph ⟨z, hz⟩, le_rfl⟩

end QG.Scalar.Dynamics.Einstein
