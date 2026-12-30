import QG.Scalar.Measurements.Stations.AngularModes.StationScale
import QG.Scalar.Measurements.Stations.Recovery.StationCode

/-! One family of fixed-level station codes before the choice of the cap. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The inner code is independent of the level, both densities,
the power cap and the scale. The outer code and integer counts may
all be fixed before increasing the cap. -/
theorem station_register (level : ℕ) (hLevel : 14 ≤ level)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (start : ℕ) :
    FiveCode fiveEncoder ∧
    ∃ C₀ ≥ (1:ℝ), ∃ (N : ℕ → ℕ) (k : (n : ℕ) → Scale (N n)),
      Nonempty (∀ n, Shares.Code (k n) fiveEncoder) ∧
      Tendsto N atTop atTop ∧ Tendsto (fun n => (k n).s) atTop atTop ∧
      (∀ n, (k n).level = level ∧ start ≤ N n ∧ 9 ≤ N n ∧
        (k n).s = ⌊Real.log (2 + (N n : ℝ))⌋₊ ∧
        (ρ/2)*N n ≤ ((k n).rows : ℝ) ∧ ((k n).rows : ℝ) ≤ ρ*N n ∧
        (δ/2)*(N n : ℝ)^2 ≤ ((k n).cols : ℝ)*(k n).s ∧
        ((k n).cols : ℝ)*(k n).s ≤ δ*(N n : ℝ)^2) ∧
      ∀ C ≥ C₀, ∀ n, Adequate (k n) C ∧
        (N n : ℝ)^3/C ≤ ((k n).qubits : ℝ) ∧ ((k n).qubits : ℝ) ≤ C*(N n : ℝ)^3 := by
  obtain ⟨C₀,hC₀,N₀,hk⟩ := stationScale_exists level hLevel hρ hδ
  obtain ⟨N₁,h₁⟩ := eventually_atTop.1 (stationBands_tendsto.eventually_ge_atTop 40)
  let offset := max (max N₀ N₁) (max start 9)
  let N (n : ℕ) := n + offset
  have hn (n : ℕ) : N₀ ≤ N n ∧ N₁ ≤ N n ∧ start ≤ N n ∧ 9 ≤ N n := by
    dsimp [N,offset]
    omega
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop a] with n hn
    exact hn.trans (Nat.le_add_right n offset)
  choose k level_eq count rows_lo rows_hi cols_lo cols_hi cap using
    fun n => hk (N n) (hn n).1
  have codes (n : ℕ) : Nonempty (Shares.Code (k n) fiveEncoder) := by
    apply stationCode_exists
    rw [count n]
    exact h₁ (N n) (hn n).2.1
  refine ⟨⟨fiveEncoder_range,fiveEncoder_two_erasure⟩, C₀,hC₀,N,k,
    ⟨fun n => Classical.choice (codes n)⟩,hN,?_,?_,fun C hC n => cap n C hC⟩
  · exact (stationBands_tendsto.comp hN).congr (fun n => (count n).symm)
  · exact fun n => ⟨level_eq n,(hn n).2.2.1,(hn n).2.2.2,count n,
      rows_lo n,rows_hi n,cols_lo n,cols_hi n⟩

end QG.Scalar.Measurements.Stations
