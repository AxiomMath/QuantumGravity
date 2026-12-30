import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading

/-! Compose the leading physical normalization with the finite corrections in the order of
`sp:III:frame-antiadjust`. -/

noncomputable section

open Set Metric

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Geometry.Dirichlet (StationaryEnergy)
open private frame_comp from QG.Scalar.Fields.Flight.Screen.FlightFrameProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

private theorem frame_enlarge {b R S : ℝ} {T : Tangent}
    (h : StationWaveFrame b R T) (hRS : R ≤ S) : StationWaveFrame b S T := by
  refine ⟨fun hf => (h.direct hf).trans (mul_le_mul_of_nonneg_right hRS (Real.sqrt_nonneg _)),?_⟩
  intro j hj hj' v hv w hw
  obtain ⟨hA,hNorm⟩ := h.inverse j hj hj' hv hw
  exact ⟨hA,hNorm.trans (mul_le_mul_of_nonneg_right hRS (Real.sqrt_nonneg _))⟩

/-- The radius precedes the member of the prior, the quantizations
and every test frequency. The empty list gives the leading map alone. -/
theorem flight_frame_physical {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (L : ℕ) (M R₀ : ℝ) :
    ∃ R ≥ R₀, 1 ≤ R ∧ ∃ D ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∃ A : FrameOp,
      FlightFrameSlice B θ D A ∧
      ∀ p : List (Factor), p.length ≤ L → (∀ q ∈ p, FlightFrameFactor b M q) →
      ∃ T : Tangent, StationWaveFrame b R T ∧ StationWaveFrame b R (tangentInv T) ∧
      ∀ {f : Amp} (hf : Amplitude f),
        (∃ h : Amplitude (T.direct f), amplitudePoint h =
          p.foldr (fun q u => NormedSpace.exp (flightFramePart q) u)
            (NormedSpace.exp A (amplitudePoint hf))) ∧
        (∃ h : Amplitude (T.inverse f), amplitudePoint h =
          NormedSpace.exp (-A) (p.foldl (fun u q => NormedSpace.exp (-flightFramePart q) u)
            (amplitudePoint hf))) := by
  obtain ⟨K,hK,D,hD,hLead⟩ := flight_frame_leading B hτ E hLift hRadius
  let R := max R₀ (Real.exp K * Real.exp (L*|M|))
  have hR : 1 ≤ R := (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hK)
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (L:ℝ)*|M|))).trans (le_max_right ..)
  refine ⟨R,le_max_left ..,hR,D,hD,?_⟩
  intro θ hθ
  obtain ⟨A,Y,hSlice,_,hY,hY',hBoth⟩ := hLead θ hθ
  refine ⟨A,hSlice,?_⟩
  intro p hp hFactor
  obtain ⟨U,hU,hU',hProd⟩ := flight_frame_product p hFactor
  have hScale : p.length*M ≤ (L:ℝ)*|M| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self M) (Nat.cast_nonneg p.length)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (abs_nonneg _))
  have hc : Real.exp K * Real.exp (p.length*M) ≤ R :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hScale) (Real.exp_pos K).le).trans (le_max_right ..)
  refine ⟨tangentComp Y U,frame_enlarge (frame_comp (Real.exp_pos _).le
    (Real.exp_pos _).le hY hU) hc,?_,?_⟩
  · rw [tangentInv_comp]
    exact frame_enlarge (frame_comp (Real.exp_pos _).le (Real.exp_pos _).le hU' hY')
      ((mul_comm ..).le.trans hc)
  intro f hf
  obtain ⟨hg,hg'⟩ := (hBoth hf).1
  obtain ⟨hv,hv'⟩ := (hProd hg).1
  obtain ⟨hk,hk'⟩ := (hProd hf).2
  obtain ⟨hl,hl'⟩ := (hBoth hk).2
  exact ⟨⟨hv,by rw [← hg']; exact hv'⟩,⟨hl,by rw [← hk']; exact hl'⟩⟩

end QG.Scalar.Fields
