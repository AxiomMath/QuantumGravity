import QG.Scalar.Measurements.Stations.Variation.StationChangeScale
import QG.Scalar.Measurements.Stations.Variation.StationMomentumDual
import QG.Scalar.Measurements.Stations.Variation.StationMomentumSplit

/-! Change of the momentum read tested against the reference Cauchy
velocity. Both estimates use the same original radial and angular test. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param}
  {B : SeedBox e hχ b τ p} {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}

/-- The physical momentum read on the original ball has a common
Lipschitz constant for all finite lists. It uses only the velocity
energy with two angular powers in the denominator. -/
theorem StationOpticalPair.momentumBound (A : StationOpticalPair B d ε cap O F)
    (E : StationaryEnergy c) (hRadius : e.radius ≤ E.radius) :
    let K := fun θ => stationChangeScale e (B.z θ)
    let P := fun θ => stationMomentumRate E (B.z θ)
    ∃ M > (0:ℝ), ∀ {L : ℝ} {J : ModeIndex → QuotientPoint → ℝ},
      StationVarySlice b J → StationVaryForm b J 1 2 L →
      ∀ θ ∈ closedBall p B.r, ∀ φ ∈ closedBall p B.r, ∀ w : Label,
      ∀ H : Harmonics, ∀ S : Finset ModeIndex, (∀ m ∈ S, m.type = .odd) →
      ∀ (C : ℝ) (W V : ModeIndex → ℝ → ℝ),
      (∀ m ∈ S, ∀ r ∈ Ioo 0 b, W m r = C * stationMomentumValue H m (K θ) (P θ w) r) →
      (∀ m ∈ S, ∀ r ∈ Ioo 0 b, V m r = C * stationMomentumValue H m (K φ) (P φ w) r) →
      |∑ m ∈ S, ∫ r in (0:ℝ)..b, (W m r - V m r) * stationWaveTime (J m) 1 (0,r)| ≤
        |C| * M * ‖θ-φ‖ * normAmp (amplitude c.hbar w) * Real.sqrt (2*L) := by
  intro K P
  have hb := B.spans.1
  obtain ⟨R,hR,hK,hDiff⟩ := A.changeScale
  obtain ⟨U,hU,D,hD,hDual⟩ := B.momentumDual E hRadius
  refine ⟨10*b*R*(D+U),by positivity,?_⟩
  intro L J hJ hL θ hθ φ hφ w H S hS C W V hW hV
  have hAmp : 0 ≤ normAmp (amplitude c.hbar w) := Real.sqrt_nonneg _
  have hCont (v : Param) (hv : v ∈ closedBall p B.r) : ContinuousOn (K v) (Icc 0 b) :=
    fun r hr => (hK v hv r hr).1.continuousAt.continuousWithinAt
  have hP (v : Param) := stationMomentum_continuous E (B.z v) w
  rw [stationMomentum_split hb H S hS (K θ) (K φ) (hCont θ hθ) (hCont φ hφ)
    (P θ w) (P φ w) (hP θ) (hP φ) hJ W V hW hV,abs_mul]
  have hDirect := stationMomentum_test hb hR.le
    (mul_nonneg (mul_nonneg hD.le (norm_nonneg (θ-φ))) hAmp)
    (K θ) (fun r hr => ⟨(hK θ hθ r hr).1,(hK θ hθ r hr).2.2⟩)
    H S hS (P θ w-P φ w) (fun i j => (hP θ i j).sub (hP φ i j))
    ((hDual w).2 θ hθ φ hφ) hJ hL
  have hScale (r : ℝ) (hr : r ∈ Icc 0 b) :
      ContDiffAt ℝ 1 (K θ - K φ) r ∧ |(K θ-K φ) r| ≤ R * ‖θ-φ‖ ∧
        |deriv (K θ-K φ) r| ≤ R * ‖θ-φ‖ := by
    have hθr := (hK θ hθ r hr).1
    have hφr := (hK φ hφ r hr).1
    rw [deriv_sub (hθr.differentiableAt one_ne_zero) (hφr.differentiableAt one_ne_zero)]
    exact ⟨hθr.sub hφr,(hDiff θ hθ φ hφ r hr).2.2⟩
  have hCoeff := stationMomentum_test hb (mul_nonneg hR.le (norm_nonneg (θ-φ)))
    (mul_nonneg hU.le hAmp) (K θ-K φ) hScale H S hS (P φ w) (hP φ)
    ((hDual w).1 φ hφ) hJ hL
  refine (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hDirect hCoeff)) (abs_nonneg C)).trans_eq ?_
  ring

end QG.Scalar.Measurements.Stations
