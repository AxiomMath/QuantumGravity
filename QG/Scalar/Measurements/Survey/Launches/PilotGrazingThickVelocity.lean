import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickOrbit
import QG.Scalar.Fields.Flight.Screen.FlightFrameSpatialVelocity

/-! The spatial velocity estimate on the pilot's prescribed thickening. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical
open QG.Canonical.Stations QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Phase" => Space3 × Space3

open private enlarge_symbol from QG.Scalar.Fields.Flight.Screen.FlightFrameSpatialVelocity

theorem pilotGrazingThickVelocity {c : Constants} (F : EinsteinFlow c) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    (∀ β ∈ cthickening ρ (closedBall center B.r),
      xNorm 6 (energyData c (seedLabel c χ β)) < cap) →
    ∀ {R M : ℝ}, 1 ≤ R → 1 ≤ M → ∀ n k : ℕ, ∀ {d : ℝ}, 0 < d →
    ∀ (order : ℕ → ℕ) (U T : ℕ → ℝ), (∀ j, 0 ≤ U j) → (∀ j, 0 ≤ T j) →
    ∀ S : ℕ × ℕ → ℝ, (∀ j, 0 ≤ S j) →
    ∃ K ≥ (1:ℝ), ∀ r : ℕ, ∀ {l t : ℝ}, 1 ≤ l → |t| < τ →
    ∀ θ ∈ cthickening ρ (closedBall center B.r),
    let y := F.flow (energyData c (seedLabel c χ θ)) t
    ∀ {p q : Space3} {m A : amplitudeSpace} {D : Phase → ℂ} {G : Component → Component → Phase → ℂ}
      {j : ℕ}, j ≤ 2 → PilotGrazingSymbolBounds l d k j order U D →
    (∀ i j, PilotGrazingSymbolBounds l d k 0 order T (G i j)) →
    FlightFrameSymbol n S l p q D G m A →
    ∀ {Y P' : FrameOp} {Q : List (Factor)} {V : Tangent}, FlightFrameAt b R Y Q V → ‖P'‖ ≤ R →
    ∀ η : ℂ, ‖η‖ = 1 → ∀ {z : Amp} (hz : Amplitude z), amplitudePoint hz = m →
    let v := flightFrameSeed c V l (η • z)
    let W := flightFrameVelocity c l (flightFrameInverse Y Q) P' η m A
    FlightFrameResidual c y (e.lift y) v W (M*(l⁻¹)^(2*r+20)) →
    normAmp (W - vectorField (F.gradient.linearization y v)) ≤ K*(l⁻¹)^r := by
  obtain ⟨δ, hδ, weak⟩ := Fields.flight_frame_weak_velocity F.gradient
  obtain ⟨C, hC, load⟩ := Fields.flight_frame_load_tests
  obtain ⟨cap, hcap, orbit⟩ := pilotGrazingThickOrbit F hτ (lt_min hδ F.gradient.positive)
  refine ⟨cap, hcap, ?_⟩
  intro x e χ hχ b center B hFlow hLift ρ hInside hSmall
  obtain ⟨O, _, _, hCover, hRegular, _⟩ := orbit B hFlow hInside hSmall
  intro R M hR hM n k d hd order U T hU hT S hS
  have hUT : U ≤ U + T := fun i => le_add_of_nonneg_right (hT i)
  have hTU : T ≤ U + T := fun i => le_add_of_nonneg_left (hU i)
  obtain ⟨K, hK, estimate⟩ := weak hR (one_le_mul_of_one_le_of_one_le hC hM) n k hd order
    (U + T) (fun i => add_nonneg (hU i) (hT i)) S hS
  refine ⟨K, hK, ?_⟩
  intro r l t hl ht θ hθ y p q m A D G j hj hD hG hSym Y P' Q V hFrame hP' η hη z hz heq v W h
  obtain ⟨hs, h₆⟩ := hRegular (θ, t) ⟨hCover hθ, abs_lt.mp ht⟩
  have hy : inBall F.gradient.radius y :=
    ⟨hs 2, (lower_X (by decide) (hs 6)).2.trans_lt (lt_min_iff.mp h₆).2⟩
  have h₄ : xNorm 4 y ≤ δ := (lower_X (by decide) (hs 6)).2.trans (lt_min_iff.mp h₆).1.le
  apply estimate r hl hy hs h₄ (enlarge_symbol hl hj hU hUT hD)
    (fun i j => enlarge_symbol hl le_rfl hT hTU (hG i j)) hSym hFrame hP' η hη hz heq
  rw [hLift] at h
  have hL := mul_nonneg (zero_le_one.trans hM) (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) (2*r+20))
  simpa only [mul_assoc] using load hL h

end QG.Scalar.Measurements.Stations
