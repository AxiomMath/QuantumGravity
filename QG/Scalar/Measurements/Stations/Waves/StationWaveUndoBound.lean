import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentLabels

/-! Uniform amplitude norm control for the inverse frame on the physical slice. -/

noncomputable section

open Set Metric

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

theorem stationWaveUndoBound (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (N : ℕ) (K : ℝ) :
    ∃ L ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ {D : ℝ} {Y : FrameOp} {q : List Factor},
      FlightFrameSlice B θ D Y → q.length ≤ N → (∀ v ∈ q, FlightFrameFactor b K v) →
      ∀ z : amplitudeSpace, ‖stationWaveUndo Y q z‖ ≤ L * ‖z‖ := by
  obtain ⟨M, _, _, _, leading⟩ := flight_frame_leading B hτ E hLift hRadius
  refine ⟨Real.exp (M + (N:ℝ)*|K|), Real.exp_nonneg _, ?_⟩
  intro θ hθ D Y q hY hN hq z
  obtain ⟨A, T, hA, _, _, hT, hLeading⟩ := leading θ hθ
  have he := stationWaveSlice_unique hA hY
  subst Y
  obtain ⟨U, _, hU, hProduct⟩ := flight_frame_product q hq
  obtain ⟨f, hf, rfl⟩ := point_repr z
  obtain ⟨hg, hFold⟩ := (hProduct hf).2
  obtain ⟨hh, hExp⟩ := (hLeading hg).2
  have hUndo : stationWaveUndo A q (amplitudePoint hf) = amplitudePoint hh := by
    rw [stationWaveUndo, ← hFold, ← hExp]
  have hCost : (q.length:ℝ)*K ≤ (N:ℝ)*|K| :=
    (mul_le_mul_of_nonneg_left (le_abs_self K) (Nat.cast_nonneg q.length)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (abs_nonneg K))
  rw [hUndo]
  change ‖ampLp (T.inverse (U.inverse f))‖ ≤ _ * ‖ampLp f‖
  rw [ampLp_norm hh, ampLp_norm hf]
  calc
    _ ≤ Real.exp M * normAmp (U.inverse f) := hT.direct hg
    _ ≤ Real.exp M * (Real.exp ((q.length:ℝ)*K) * normAmp f) :=
      mul_le_mul_of_nonneg_left (hU.direct hf) (Real.exp_nonneg _)
    _ = Real.exp (M + (q.length:ℝ)*K) * normAmp f := by rw [Real.exp_add, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (add_le_add_right hCost M))
      rw [← ampLp_norm hf]
      exact norm_nonneg _

end QG.Scalar.Measurements.Stations
