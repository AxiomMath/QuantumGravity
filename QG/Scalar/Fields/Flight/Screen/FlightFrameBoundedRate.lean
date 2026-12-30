import QG.Scalar.Fields.Flight.Screen.FlightFrameChain
import QG.Scalar.Fields.Flight.Corrections.FlightFramePartSlope
import QG.Scalar.Fields.Flight.Screen.FlightFrameDerivative
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

/-! Price the derivative before applying the inverse to either sign.
The bound is uniform on the whole widened parameter set. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Geometry.Dirichlet (StationaryEnergy)
open private frame_shift_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameAdjustment

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

private theorem inverse_fold (Y : ℝ → FrameOp) (p : List (ℝ → Factor)) (s : ℝ) :
    flightFrameInverse (Y s) (p.map (fun q => q s)) =
      (p.map (fun q (r : ℝ) => flightFramePart (q r))).foldr
        (fun q X => X * NormedSpace.exp (-q s)) (NormedSpace.exp (-Y s)) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    simp only [List.map_cons,List.foldr_cons,flightFrameInverse,ih]
    rfl

theorem flight_frame_bounded_rate {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set Param} (hK : IsCompact K) (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1})
    {d D V : ℝ} (hd : d < τ) (hD : 0 ≤ D) (L : ℕ) (hV : 1 ≤ V) :
    ∃ M ≥ (1:ℝ), ∀ {θ : Param}, θ ∈ K → ∀ {Y : ℝ → FrameOp},
    (∀ s, |s| < d → FlightFrameLogAt B θ s D (Y s)) →
    ∀ {t : ℝ}, |t| < d → ∀ (p : List (ℝ → Factor)), p.length ≤ L →
    (∀ q ∈ p, FlightFrameShift b V (q t) ∧
      DifferentiableAt ℝ (fun s => (q s).1) t ∧ DifferentiableAt ℝ (fun s => (q s).2) t ∧
      ‖deriv (fun s => (q s).1) t‖ ≤ V ∧ ‖deriv (fun s => (q s).2) t‖ ≤ V) →
    let P := fun s => flightFrameInverse (Y s) (p.map (fun q => q s))
    DifferentiableAt ℝ P t ∧ ‖P t‖ ≤ M ∧ ‖deriv P t‖ ≤ M := by
  obtain ⟨H,_,hY'⟩ := flight_frame_leading_rate B E hLift hRadius hK hIn hd
  let C := max V (max H (‖radialAngularFactor‖*D))
  have hVC : V ≤ C := le_max_left ..
  have hHC : H ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hDC : ‖radialAngularFactor‖*D ≤ C := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨M,hM,hProduct⟩ := flight_frame_chain (E := FrameOp)
    ContinuousLinearMap.norm_id_le (hV.trans hVC) L
  refine ⟨M,hM,?_⟩
  intro θ hθ Y hY t ht p hp hq P
  obtain ⟨hTime,hRate⟩ := hY' hθ hY t ht
  have hNorm : ‖Y t‖ ≤ C := ((hY t ht).factor hD).1.2.1.trans hDC
  dsimp only [P]
  simp_rw [inverse_fold]
  apply hProduct hTime hNorm (hRate.trans hHC) _ (by rwa [List.length_map])
  intro f hf
  obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hShift,ha,hb,ha',hb'⟩ := hq q hmem
  obtain ⟨hPart,hDeriv⟩ := flight_frame_part_slope q ha hb ha' hb'
  exact ⟨hPart,(frame_shift_norm hShift).trans hVC,hDeriv.trans hVC⟩

end QG.Scalar.Fields
