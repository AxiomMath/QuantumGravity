import QG.Scalar.Measurements.Stations.AngularModes.StationAngularGrid

/-! Keep the actual height and azimuth frequencies of the embedding through
synthesis, Gram correction and the subsequent launch estimates. -/

noncomputable section

open Filter QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- One embedding used on all disks. The aperture may be chosen arbitrarily
small before choosing the column density. -/
structure StationAngularLattice {N : ℕ} (k : Scale N) (p : ℕ) (L A u D : ℝ) where
  m : (Fin k.cols × Fin k.s) ↪ ℕ × ℕ
  scale : 0 < N
  aperture : 0 < L ∧ 0 < A ∧ 0 < u ∧ 0 < D
  freq : ∀ i, (p:ℝ) * (m i).1 / N ∈ Set.Ioo L (L+A) ∧
    (p:ℝ) * (m i).2 / N ∈ Set.Ioo u (u+D) ∧
    |(p:ℝ) * (m i).2 / N - stationBandCentre u D i.2| ≤ D/(4*k.s)

theorem stationAngularLattice {p : ℕ} {L A u D : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hA : 0 < A) (hu : 0 < u) (hD : 0 < D) :
    ∃ δ > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ k : Scale N,
      (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 → Nonempty (StationAngularLattice k p L A u D) := by
  obtain ⟨δ,hδ,N₀,hGrid⟩ :=
    stationAngularGrid (Nat.cast_pos.mpr hp) hp hL hA hu hD
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_gt_atTop (0:ℕ)] with N hN hpos
  intro k hk
  obtain ⟨m,hm⟩ := hGrid N hN k hk
  exact ⟨⟨m,hpos,⟨hL,hA,hu,hD⟩,hm⟩⟩

namespace StationAngularLattice

variable {N p : ℕ} {k : Scale N} {L A u D : ℝ} (G : StationAngularLattice k p L A u D)

theorem lower (i : Fin k.cols × Fin k.s) : u*N < (p:ℝ)*(G.m i).2 :=
  (lt_div_iff₀ (Nat.cast_pos.mpr G.scale)).mp (G.freq i).2.1.1

theorem positive (i : Fin k.cols × Fin k.s) : 0 < (G.m i).2 := by
  have h := (mul_pos G.aperture.2.2.1 (Nat.cast_pos.mpr G.scale)).trans (G.lower i)
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero] at h
  exact (lt_irrefl _ h)

/-- A common frequency bound for fixed orders of differentiation. -/
theorem bounds :
    1 ≤ (1+L+A+u+D)*N ∧ ∀ i, |(p:ℝ)*(G.m i).1| ≤ (1+L+A+u+D)*N ∧
      |(p:ℝ)*(G.m i).2| ≤ (1+L+A+u+D)*N := by
  obtain ⟨hL,hA,hu,hD⟩ := G.aperture
  have hn : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr G.scale
  have hn' : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) hn, fun i => ?_⟩
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact ⟨((div_lt_iff₀ hn').mp (G.freq i).1.2).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) hn'.le),
    ((div_lt_iff₀ hn').mp (G.freq i).2.1.2).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) hn'.le)⟩

end StationAngularLattice
end QG.Scalar.Measurements.Stations
