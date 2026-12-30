import QG.Scalar.Measurements.Stations.Variation.StationVaryForm

/-! Sum the lifted half-energy budgets for the two Cauchy slots. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationVarySynthesis.lift_sum {c : Constants} {b L Q : ℝ} {D : Set Param}
    {W : D → Label → ModeIndex → ℝ × ℝ → ℝ}
    {N : ℕ} {a : D → Amp} {J : D → ModeIndex → ℝ × ℝ → ℝ}
    (h : StationVarySynthesis c b W N L Q a J)
    (hN : 0 < N) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (θ φ : D)
    {K M : ℝ} (hK : 0 < K) (hM : 0 < M) (S : Finset ModeIndex) :
    let E := fun m => stationWaveCut b 0 0 m ((J θ-J φ) m) 0
    Real.sqrt (∑ m ∈ S, K * ((N:ℝ) * (M * (2 * E m) / (1+(m.degree:ℝ))^2) +
      (N:ℝ)⁻¹ * (M * (2 * E m)))) ≤
      2 * Real.sqrt (K*M*L) * N * ‖θ.val-φ.val‖ * Real.sqrt Q := by
  intro E
  let n : ℝ := N
  let distance := ‖θ.val-φ.val‖
  let weighted (m : ModeIndex) := E m / (1+(m.degree:ℝ))^2
  have hn : 0 < n := by
    change (0:ℝ) < (N:ℝ)
    exact_mod_cast hN
  obtain ⟨hMode, hSummable₀, hTotal₀⟩ := h.difference θ φ 0 (by decide)
  obtain ⟨_, hSummable₂, hTotal₂⟩ := h.difference θ φ 2 le_rfl
  have hE (m : ModeIndex) : 0 ≤ E m := (hMode m).2
  have hSum₀ : ∑ m ∈ S, E m ≤ L*n^3*distance^2*Q := by
    have hFinite := hSummable₀.sum_le_tsum S (fun m _ => by
      simpa only [pow_zero, div_one] using hE m)
    simpa only [pow_zero, div_one, Nat.sub_zero] using hFinite.trans hTotal₀
  have hSum₂ : ∑ m ∈ S, weighted m ≤ L*n*distance^2*Q := by
    have hFinite := hSummable₂.sum_le_tsum S (fun m _ => div_nonneg (hE m) (sq_nonneg _))
    simpa only [Nat.reduceSub, pow_one] using hFinite.trans hTotal₂
  have hBudget :
      (∑ m ∈ S, K * (n * (M * (2 * E m) / (1+(m.degree:ℝ))^2) +
        n⁻¹ * (M * (2 * E m)))) ≤ (2 * Real.sqrt (K*M*L) * n * distance * Real.sqrt Q)^2 := by
    calc
      _ = 2*K*M * (n * (∑ m ∈ S, weighted m) + n⁻¹ * (∑ m ∈ S, E m)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        dsimp only [weighted]
        ring
      _ ≤ 2*K*M * (n * (L*n*distance^2*Q) + n⁻¹ * (L*n^3*distance^2*Q)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hSum₂ hn.le)
          (mul_le_mul_of_nonneg_left hSum₀ (inv_nonneg.mpr hn.le))) (by positivity)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt (show 0 ≤ K*M*L by positivity)]
        field_simp [hn.ne']
        ring
  exact (Real.sqrt_le_sqrt hBudget).trans_eq (Real.sqrt_sq (by positivity))

end QG.Scalar.Measurements.Stations
