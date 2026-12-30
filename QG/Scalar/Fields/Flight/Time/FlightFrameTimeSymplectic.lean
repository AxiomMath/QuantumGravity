import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp

/-! The bounded inverse of the normalized frame preserves the physical
symplectic pairing and is onto the screen. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

open private frameExponentialEquiv frameExponential_path from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

theorem flight_frame_time_symplectic {I : Set (Param × ℝ)} (hI : IsOpen I)
    {p : Param × ℝ → Function3} (hp : FlightFrameCoefficient I p)
    {t : Param × ℝ} (ht : t ∈ I) {b M : ℝ} {q : List (Factor)}
    (hq : ∀ a ∈ q, FlightFrameFactor b M a) :
    let W := flightFrameInverse (pilotGrazingLogOp (p t)) q
    (∀ u v, (⟪W u,W v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧ Function.Surjective W := by
  have hExp (B : FrameOp)
      (hB : ∀ u v, (⟪u,B v⟫_ℂ).im = (⟪v,B u⟫_ℂ).im) :
      (∀ u v, (⟪(NormedSpace.exp (-B)) u,(NormedSpace.exp (-B)) v⟫_ℂ).im =
        (⟪u,v⟫_ℂ).im) ∧ Function.Surjective (NormedSpace.exp (-B) : FrameOp) := by
    let E := frameExponentialEquiv (-B)
    change (∀ u v, (⟪E u,E v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧ Function.Surjective E
    refine ⟨?_, E.surjective⟩
    intro u v
    apply QG.Scalar.Dynamics.Radiation.broad_tangent_symplectic (A := fun _ => -B) (t := 1) (T := E)
    · intro w
      obtain ⟨f, hZero, hOne, hDeriv⟩ := frameExponential_path (-B) w
      exact ⟨f, hZero, hOne, fun s _ => hDeriv s⟩
    · have hNeg (x y : amplitudeSpace) :
          (⟪x,(-B) y⟫_ℂ).im = (⟪y,(-B) x⟫_ℂ).im := by
        simp only [neg_apply, inner_neg_right, Complex.neg_im, hB x y]
      exact fun _ _ => hNeg
  let A := pilotGrazingLogOp (p t)
  have hA : ∀ u v, (⟪u,A v⟫_ℂ).im = (⟪v,A u⟫_ℂ).im :=
    ((flight_frame_log_symmetry hI hp ht).2 A (pilotGrazingLogOp_kernel hI hp ht).1).1
  change (∀ u v, (⟪flightFrameInverse A q u,flightFrameInverse A q v⟫_ℂ).im =
    (⟪u,v⟫_ℂ).im) ∧ Function.Surjective (flightFrameInverse A q)
  induction q with
  | nil =>
      simpa only [flightFrameInverse] using hExp A hA
  | cons a q ih =>
      obtain ⟨hTail, hTailSurj⟩ := ih (fun r hr => hq r (List.mem_cons_of_mem a hr))
      obtain ⟨hAdj, hLeft, hRight, _⟩ := hq a List.mem_cons_self
      obtain ⟨B, hB, hSym, _, _, _⟩ := flight_frame_correction a.1 a.2 hAdj hLeft hRight
      have hPart : flightFramePart a = B := ContinuousLinearMap.ext fun u => (hB u).symm
      obtain ⟨hHead, hHeadSurj⟩ := hExp B hSym
      rw [flightFrameInverse, hPart]
      exact ⟨fun u v => (hTail _ _).trans (hHead u v), hTailSurj.comp hHeadSurj⟩

end QG.Scalar.Fields
