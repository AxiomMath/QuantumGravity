import QG.Scalar.Measurements.Stations.Ward.StationWardBallSign
import QG.Scalar.Measurements.Stations.Ward.StationWardBallTail
import QG.Scalar.Measurements.Stations.Ward.StationWardCoreSum

/-! Local packet tests supply the finite-list Ward exclusion hypotheses. -/

open QG.ScalarModel QG.ScalarModel.Null QG.Boson MeasureTheory Metric
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The sign and band-tail estimates hold with a common column bound. -/
theorem stationWardBallExclusion {R A : ℝ} (hR : 1 < R) (hA : 0 < A) :
    ∃ B ≥ A, ∀ K : StationWardColumns,
      (∀ i y, StationWaveAnnular y → StationWardDomain (K i y) ∧
        ∃ v, Amplitude v ∧ K i y = ampLp v) →
      (∀ (i : ModeIndex × ℤ) y, StationWaveAnnular y →
        let n := 1+|(i.2:ℝ)|
        let q := 1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|
        ∀ s ≥ (2:ℝ), (0 ≤ i.2 ∨ n > R*(1+s^2) ∨ R*n < 1+s^2) →
        ∀ p : Space3, ‖p‖ = 1 → ∀ z : Amp, Annular z → normAmp z = 1 →
          tsupport z ⊆ ball (s^2 • p) 10 → |(⟪ampLp z,K i y⟫_ℂ).im| ≤
            A*‖y‖/(q+s^2)^17) →
      StationWardExclusion (6*R) B K := by
  obtain ⟨C₁, _, sign⟩ := stationWardBallSign
  obtain ⟨C₂, _, tail⟩ := stationWardBallTail
  let B := max A (max (C₁ * A) (C₂ * A))
  have hSign : C₁ * A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hTail : C₂ * A ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let n (i : ModeIndex × ℤ) : ℝ := 1 + |(i.2 : ℝ)|
  let q (i : ModeIndex × ℤ) : ℝ := 1 + 1 + (i.1.degree : ℝ) + |(i.2 : ℝ)|
  have hn (i : ModeIndex × ℤ) : 1 ≤ n i := le_add_of_nonneg_right (abs_nonneg _)
  have hq (i : ModeIndex × ℤ) : 1 ≤ q i := by
    dsimp only [q]
    linarith [Nat.cast_nonneg (α := ℝ) i.1.degree, abs_nonneg (i.2 : ℝ)]
  have hScale (D : ℝ) (hD : D * A ≤ B) (i : ModeIndex × ℤ) (m : ℕ)
      (y : Lp ℂ 2 (volume : Measure ℝ)) :
      D * (A * ‖y‖) / (q i)^m ≤ B * ‖y‖ / (q i)^m := by
    rw [← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      (pow_nonneg (zero_le_one.trans (hq i)) m)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro K domain test
  have hRead {i : ModeIndex × ℤ} {y : Lp ℂ 2 (volume : Measure ℝ)} (hy : StationWaveAnnular y)
      {v : Amp} (hv : Amplitude v) (hRep : K i y = ampLp v) :
      ∀ s ≥ (2 : ℝ), (0 ≤ i.2 ∨ n i > R * (1 + s^2) ∨ R * n i < 1 + s^2) →
      ∀ p : Space3, ‖p‖ = 1 → ∀ z : Amp, Annular z → normAmp z = 1 →
        tsupport z ⊆ ball (s^2 • p) 10 → |(pairAmp z v).im| ≤ A * ‖y‖ / (q i + s^2)^17 := by
    intro s hs hCase p hp z hz hNorm hSupp
    rw [← ampLp_inner hz.1 hv, ← hRep]
    exact test i y hy s hs hCase p hp z hz hNorm hSupp
  refine ⟨fun i y hy => (domain i y hy).1, ?_, ?_⟩
  · intro i hi y hy
    obtain ⟨_, v, hv, hRep⟩ := domain i y hy
    rw [hRep]
    exact (sign (hq i) (mul_nonneg hA.le (norm_nonneg y)) hv
      (fun s hs => hRead hy hv hRep s hs (Or.inl hi))).trans (hScale C₁ hSign i 13 y)
  · intro i y hy
    obtain ⟨hd, v, hv, hRep⟩ := domain i y hy
    change ‖stationWardUp (K i y) - stationWardBand (n i / (6 * R)) (6 * R * n i)
      (stationWardUp (K i y))‖ ≤ B * ‖y‖ / (q i)^14
    rw [hRep] at hd ⊢
    exact (tail hR (hn i) (hq i) (mul_nonneg hA.le (norm_nonneg y)) hv hd
      (fun s hs hOff => hRead hy hv hRep s hs (Or.inr hOff))).trans (hScale C₂ hTail i 14 y)

end QG.Scalar.Measurements.Stations
