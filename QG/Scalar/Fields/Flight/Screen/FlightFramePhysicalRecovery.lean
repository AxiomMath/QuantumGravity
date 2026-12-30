import QG.Scalar.Fields.Flight.Screen.FlightFrameWeakRecovery
import QG.Scalar.Fields.Flight.Screen.FlightFrameStationaryAction
import QG.Scalar.Fields.Flight.Screen.FlightFrameSymplecticRead

/-! The two residuals in physical space for the actual moving
Hamiltonian. All tests use the same strong approximate auxiliary. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

def flightFrameResponse (c : Constants) (y : Amp) (p : Aux) (v : Amp) (a : Aux)
    (w : Amp) (b : Aux) (x : Space3) : ℝ :=
  fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (flightFrameBase c y p x)
    (flightFrameVariation c v a x) (flightFrameVariation c w b x)

def flightFramePairing (W w : Amp) (x : Space3) : ℝ :=
  ∑ i : Component, (velocity W i x * position w i x - position W i x * velocity w i x)

/-- The auxiliary test may be compact, the free test is the
Hamiltonian rotation of a smooth argument. -/
theorem flight_frame_physical_recovery {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ),
    ∀ {y v W : Amp}, inBall G.radius y → SmoothEnergy y → xNorm 4 y ≤ δ →
    SmoothEnergy v → SmoothEnergy W → (∀ k : Space3, ‖k‖ < 1 → W k = 0) →
    ∀ (a : Auxiliary 2) {L : ℝ}, 0 ≤ L →
    let H := flightFrameResponse c y (B.lift y) v (realizeAux a)
    (∀ d : TestAux, compactAux d → |∫ x, H 0 (testAux d) x| ≤ L * dirichlet (testAux d)) →
    (∀ w : Amp, SmoothEnergy w → let z := vectorField w
      |∫ x, flightFramePairing W z x + H z 0 x| ≤ L * (xNorm 2 z + xNorm 3 w)) →
    (normAmp (W - vectorField (G.linearization y v)))^2 ≤ C * L * (xNorm 4 W + xNorm 4 v) := by
  obtain ⟨δ,hδ,C,hC,recover⟩ := flight_frame_weak_recovery G
  obtain ⟨r,hr,action⟩ := flight_frame_stationary_action B
  refine ⟨min δ r,lt_min hδ hr,C,hC,?_⟩
  intro y v W hy hs hSmall hv hW hGap a L hL H aux free
  have hy' : inBall B.radius y := ⟨hy.1,hy.2.trans_le G.subset⟩
  have hR := (lower_X (by decide : 2 ≤ 4) (hs 4)).2.trans (le_min_iff.mp hSmall).2
  apply recover hy hs (le_min_iff.mp hSmall).1 hv hW a hL
  · intro d hd
    have h := (action hy' hs hR hv x_zero a (includeAux 2 d)).2
    rw [coordinates_zero,realizeAux_test] at h
    rw [h]
    exact aux d hd
  · intro w hw
    have hZero : realizeAux (0 : Auxiliary 2) = 0 := by
      simp [realizeAux]
      rfl
    obtain ⟨hi,he⟩ := action hy' hs hR hv (tangent_vectorField_smooth hw) a 0
    obtain ⟨hp,hp'⟩ := flight_frame_symplectic_read hW hw hGap
    rw [hZero] at hi he
    rw [hp',he,← integral_add hp hi]
    exact free w hw

end QG.Scalar.Fields
