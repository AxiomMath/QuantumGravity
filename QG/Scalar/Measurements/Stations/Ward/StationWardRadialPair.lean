import QG.Scalar.Measurements.Stations.Ward.StationWardWindowColumn

/-! The paired time columns retain the pointwise radial factor. -/

open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardRadialPair {T h : ℝ} (ht : 0 < T)
    {ψ : ℝ × ℝ → ℝ} (cut : StationWaveWindow 0 T h ψ) :
    ∃ K ≥ (0:ℝ), ∀ {r M : ℝ}, 0 < r → 0 ≤ M → ∀ {Z Y : ℝ × ℝ → ℝ},
      (∀ t : ℝ, (t,r) ∈ tsupport ψ →
        ContDiffAt ℝ ∞ (fun s => Z (s,r)) t ∧ |Z (t,r)| ≤ M * r) →
      (∀ t : ℝ, (t,r) ∈ tsupport ψ →
        ContDiffAt ℝ ∞ (fun s => Y (s,r)) t ∧ |Y (t,r)| ≤ M * r) →
      ∀ k : ℤ, ‖stationWaveTimeColumn T (fun t => ψ (t,r)) Z k r +
        Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) Y k r‖ ≤ K * M * r := by
  obtain ⟨A, hA, hWindow⟩ := stationWardWindowColumn ht cut 0
  refine ⟨2 * A, by positivity, ?_⟩
  intro r M hr hM Z Y hZ hY k
  have hColumn {W : ℝ × ℝ → ℝ}
      (hW : ∀ t : ℝ, (t,r) ∈ tsupport ψ →
        ContDiffAt ℝ ∞ (fun s => W (s,r)) t ∧ |W (t,r)| ≤ M * r) :
      ‖stationWaveTimeColumn T (fun t => ψ (t,r)) W k r‖ ≤ A * (M * r) := by
    have hDeriv (t : ℝ) (ht' : (t,r) ∈ tsupport ψ) :
        ContDiffAt ℝ ∞ (fun s => W (s,r)) t ∧
          ∀ j ≤ (0 : ℕ), |iteratedDeriv j (fun s => W (s,r)) t| ≤ M * r := by
      refine ⟨(hW t ht').1, ?_⟩
      intro j hj
      rw [Nat.le_zero.mp hj, iteratedDeriv_zero]
      exact (hW t ht').2
    simpa only [pow_zero, one_mul] using hWindow hr (mul_nonneg hM hr.le) hDeriv k
  calc
    _ ≤ ‖stationWaveTimeColumn T (fun t => ψ (t,r)) Z k r‖ +
        ‖stationWaveTimeColumn T (fun t => ψ (t,r)) Y k r‖ := by
      simpa only [norm_mul, Complex.norm_I, one_mul] using
        norm_add_le (stationWaveTimeColumn T (fun t => ψ (t,r)) Z k r)
          (Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) Y k r)
    _ ≤ A * (M * r) + A * (M * r) := add_le_add (hColumn hZ) (hColumn hY)
    _ = (2 * A) * M * r := by ring

end QG.Scalar.Measurements.Stations
