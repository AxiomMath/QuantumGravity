import QG.Scalar.Dynamics.Einstein.Response.ResponseColourStep
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveHistory
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveBall
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseShort

/-! A single collection of curves, with the same labels on shared
prefixes and the same closed strength ball for all marked cuts. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

theorem ResponseColour.short {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c}
    (h : ResponseColour Z F) (hF : NewtonLocalRotation Z F) (A : Shear c) (a : TestsAtMarks) :
    ResponseShort (base c) A completedSectors Z.inner.map a := by
  intro L hL
  let G := responseRoot W ∘ L
  have hG (n) : 1 ≤ G n := response_root_one W (L n)
  obtain ⟨X,hX,hRot⟩ := response_curve_history a hG
    (fun _ hx _ hb => (hx.cut_labels c hL (hb.mono fun n hn =>
      hn.trans_lt (half_lt_self (response_width_pos (hG n))))))
    (h.step hF A hL)
  exact ⟨_,_,response_control_ball c W a hL hX,hRot⟩

end QG.Scalar.Dynamics.Einstein
