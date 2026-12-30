import QG.Spectral.Powers

/-! Iteration of an exact conjugation of the first shifted energy graph. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel QG.Spectral

/-- An exact first-power conjugation lowers the input graph order by one at
each step. Its fixed-order coefficients multiply without a Stone exponential. -/
theorem conjugatedEnergy_power_graph {H : Hilbert} {A : Spectrum H}
    (hA : A.nonnegative) (U : Unitary H H) {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (hStep : ∀ j < m, ∀ {v w : H.E}, Graph (A.power ((j + 1 : ℕ) : ℝ)) v w →
      ∃ z y, Graph (A.power 1) (U v) (U z) ∧ Graph (A.power j) z y ∧ ‖y‖ ≤ K * ‖w‖)
    {v w : H.E} (hw : Graph (A.power m) v w) :
    A.graphBound m (U v) (K ^ m * ‖w‖) := by
  induction m generalizing v w with
  | zero =>
      rw [Nat.cast_zero, powerZero] at hw
      refine ⟨U v, ?_, ?_⟩
      · rw [Nat.cast_zero, powerZero]
      · simp [← hw]
  | succ m ih =>
      obtain ⟨z, y, hz, hY, hn⟩ := hStep m (Nat.lt_succ_self _) hw
      obtain ⟨t, ht, htNorm⟩ := ih (fun j hj => hStep j (hj.trans (Nat.lt_succ_self _))) hY
      refine ⟨t, ?_, ?_⟩
      · rw [Nat.cast_succ, add_comm]
        exact (powerAdd hA 1 (Nat.cast_nonneg m) _ _).mpr ⟨U z, hz, ht⟩
      · exact htNorm.trans (by rw [pow_succ, mul_assoc]; gcongr)

end QG.Scalar.Integration
