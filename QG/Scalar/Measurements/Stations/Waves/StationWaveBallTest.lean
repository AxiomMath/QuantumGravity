import QG.Scalar.Measurements.Stations.Waves.StationWaveBallMoment
import QG.Scalar.Measurements.Stations.Waves.StationWaveBallPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveBallPrice
import QG.Scalar.Measurements.Stations.Waves.StationWaveBallShell

/-! Assemble the moment tests on unit balls into a uniform incident frequency estimate. -/

noncomputable section

open Filter MeasureTheory Metric Set

namespace QG.Scalar.Measurements.Stations

open ScalarModel Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

/-- A translated slot is tested only within distance nine of a single
carrier. Averaging over the centre costs two powers, including for inputs
with no upper bound on their frequency support. -/
theorem stationWaveBallTest :
    ∃ C > (0:ℝ), ∀ {T : FourierLp →L[ℝ] Radial} {b δ H d w M : ℝ} {sign : Prop},
    0 < b → 0 < δ → 1 ≤ H → 0 ≤ d → 0 ≤ M →
    (∀ s ≥ (2:ℝ), ∀ p : Space3, ‖p‖ = 1 → (sign ∨ |w| < δ*(1+s^2)) →
      ∀ f : FourierLp, (∀ᵐ k ∂volume, f k ≠ 0 → ‖k-s^2 • p‖ ≤ 9) →
      (∀ m, FlightFrameMoment s p m f (6^m * ‖f‖)) →
        ‖T f‖ ≤ M * ‖f‖ / (1+s^2+d)^15) →
    ∀ u : FourierLp, ((sign ∧ H = 1) ∨ (|w| < δ/(1+b)*H ∧
      ∀ᵐ k ∂volume, u k ≠ 0 → H < 1+b*‖k‖)) →
    ‖T u‖ ≤ C * ((2+b)^13 * M / (1+H+d)^13) * ‖u‖ := by
  obtain ⟨C,hC,price⟩ := stationWaveBallPrice
  refine ⟨C,hC,?_⟩
  intro T b δ H d w M sign hb hδ hH hd hM test u cut
  obtain ⟨f,hf,meas,sq,mass,pair,full⟩ := stationWaveBallPair T u
  have hH₀ := zero_lt_one.trans_le hH
  refine price (v := T u) (f := fun y => T (f y)) (w := fun y => ‖f y‖)
    (norm_nonneg u) (by positivity) (fun _ => norm_nonneg _) meas sq mass pair full ?_
  intro y
  by_cases empty : f y = 0
  · simp only [empty,map_zero,norm_zero,mul_zero,zero_div,le_refl]
  have support : ∀ᵐ k ∂volume, f y k ≠ 0 → k ∈ closedBall y 1 := by
    filter_upwards [hf y] with k hk
    intro h
    by_contra h'
    exact h (hk.trans (indicator_of_notMem h' _))
  have branch : (sign ∧ H = 1) ∨
      (|w| < δ/(1+b)*H ∧ ∃ k ∈ closedBall y 1, H < 1+b*‖k‖) := by
    rcases cut with first | ⟨gap,onShell⟩
    · exact Or.inl first
    refine Or.inr ⟨gap,?_⟩
    by_contra h
    apply empty
    apply Lp.ext
    filter_upwards [support,hf y,onShell,Lp.coeFn_zero ℂ 2 (volume : Measure Space3)]
      with k hs hk hu hz
    rw [hz]
    by_contra ne
    have hmem := hs ne
    rw [indicator_of_mem hmem] at hk
    exact h ⟨k,hmem,hu (hk ▸ ne)⟩
  obtain ⟨s,hs,hscale,p,hp,near,moments⟩ := stationWaveBallMoment y
  obtain ⟨allowed,weight⟩ := stationWaveBallShell hb hδ hH hd y hscale branch
  have localTest := test s hs p hp allowed (f y)
    (support.mono fun k hk ne => near k (hk ne)) (moments _ support)
  refine localTest.trans ((weight (M * ‖f y‖) (by positivity)).trans_eq ?_)
  rw [← mul_assoc, div_mul_eq_mul_div]

end QG.Scalar.Measurements.Stations
