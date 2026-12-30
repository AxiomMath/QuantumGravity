import QG.Scalar.Geometry.Flow.ReadingWeighted
import QG.Scalar.Geometry.Flow.JetUniform

/-! Uniform order-zero and order-two tangent bounds on a fixed signed interval. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical.BH.RegularFlow

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Geometry.EinsteinFlow (TangentWindow)

set_option autoImplicit false

/-- At sufficiently small entrances the entire signed interval lies in
the prescribed ball, with uniform tangent bounds at orders zero and two. -/
theorem stationVary_growth {c : Constants} (F : Geometry.EinsteinFlow c) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    ∃ d > 0, d ≤ F.size ∧ ∃ K ≥ 1,
      ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ d → ∀ t, |t| ≤ r →
        inBall R (F.flow y t) ∧ SmoothEnergy (F.flow y t) ∧
        ∀ {v : Amp}, SmoothEnergy v →
          SmoothEnergy (F.tangent y v t) ∧
          normAmp (F.tangent y v t) ≤ K * normAmp v ∧
          xNorm 2 (F.tangent y v t) ≤ K * xNorm 2 v := by
  obtain ⟨D, K₀, W⟩ := F.tangent_window
  obtain ⟨ρ, hρ, hρGradient, hJet⟩ := F.gradient.jet_uniform
  obtain ⟨J, hJ, hJet⟩ := hJet 5
  have hGrowth : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hGrowthPos : 0 < F.growth := zero_lt_one.trans_le hGrowth
  let T := 2*r
  have hT : 0 < T := by dsimp [T]; positivity
  have hrT : r < T := by dsimp [T]; linarith only [hr]
  let E := min D (min (min ρ R / 2) (F.time / (8*T)))
  have hE : 0 < E := lt_min W.positive
    (lt_min (half_pos (lt_min hρ hR)) (div_pos F.sizes.2.1 (by positivity)))
  let d := E / (2*F.growth)
  have hd : 0 < d := div_pos hE (by positivity)
  let ε := 2*F.growth*d
  have hεE : ε = E := mul_div_cancel₀ E (show 2*F.growth ≠ 0 by positivity)
  have hε : 0 < ε := hεE.symm ▸ hE
  have hdε : d ≤ ε := le_mul_of_one_le_left hd.le (by linarith only [hGrowth])
  have hεD : ε ≤ D := hεE.le.trans (min_le_left _ _)
  have hdSize : d ≤ F.size := (hdε.trans hεD).trans W.small
  have hεSmall : ε < min ρ R := by
    rw [hεE]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self (lt_min hρ hR))
  have hεTime : ε ≤ F.time / (8*T) :=
    hεE.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLong : 8*T ≤ F.time / ε := by
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 8*T by positivity)).mp hεTime
  have hTime : 4*T < F.time / ε := by linarith only [hLong, hT]
  have hTTime : T ≤ F.time / ε := by linarith only [hLong, hT]
  obtain ⟨C, hC, hCommutator⟩ := F.gradient.linearizedVelocityCommutator_bound 4 hε.le hJ.le
  let L := TangentWindow.weightedGrowth 2 K₀ C T
  let K := max K₀ L
  refine ⟨d, hd, hdSize, K, W.bound.trans (le_max_left _ _), ?_⟩
  intro y hy hSmall t ht
  have hεWindow : ε ∈ Ioc 0 D := ⟨hε, hεD⟩
  have hInitial : xNorm 6 y ≤ ε := hSmall.trans hdε
  have hInterval := W.interval hεWindow hy hInitial
  have hDynamics := F.dynamics hy hSmall ⟨hd, hdSize⟩
  have hFlowSize (s : ℝ) (hs : |s| ≤ T) : xNorm 6 (F.flow y s) ≤ ε := by
    have hsTime : |s| ≤ F.time / d := (hs.trans hTTime).trans
      (div_le_div_of_nonneg_left F.sizes.2.1.le hd hdε)
    exact ((hDynamics.2.2 s hsTime).1).trans
      (by dsimp only [ε]; nlinarith only [mul_nonneg hGrowthPos.le hd.le])
  have hFlowSmooth (s : ℝ) (hs : |s| ≤ T) : SmoothEnergy (F.flow y s) :=
    (hInterval.solved.2 s (abs_le.mp (hs.trans hTTime))).2.1
  have hFlowBall (s : ℝ) (hs : |s| ≤ T) : inBall (min ρ R) (F.flow y s) :=
    ⟨hFlowSmooth s hs 2,
      (((lower_X (by decide : 2 ≤ 6) (hFlowSmooth s hs 6)).2).trans
        (hFlowSize s hs)).trans_lt hεSmall⟩
  have hWeighted : ∀ {w : Amp}, SmoothEnergy w → ∀ s, |s| < T →
      xNorm 2 (F.tangent y w s) ≤ L * xNorm 2 w :=
    W.weighted_bound_of_commutator hεWindow hy hInitial hTime hFlowSize hC
      (fun s hs {_} hv {_} hn a => by
        have hBall := hFlowBall s hs.le
        have hρBall : inBall ρ (F.flow y s) := ⟨hBall.1, hBall.2.trans_le (min_le_left _ _)⟩
        exact hCommutator ⟨hρBall.1, hρBall.2.trans_le hρGradient⟩
          (hFlowSmooth s hs.le) hv (hFlowSize s hs.le) (hJet _ hρBall) (by omega) a)
  have htT : |t| < T := ht.trans_lt hrT
  have htTime : |t| ≤ F.time / ε := htT.le.trans hTTime
  have hBall := hFlowBall t htT.le
  refine ⟨⟨hBall.1, hBall.2.trans_le (min_le_right _ _)⟩, hFlowSmooth t htT.le, ?_⟩
  intro v hv
  exact ⟨(hInterval.equation v hv t htTime).1,
    (hInterval.bound v hv t htTime).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
    (hWeighted hv t htT).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (xNorm_nonneg _ _))⟩

end QG.Scalar.Measurements.Stations
