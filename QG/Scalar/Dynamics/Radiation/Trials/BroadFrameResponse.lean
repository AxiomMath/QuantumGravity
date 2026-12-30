import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTransferPair
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadFrameSeparation
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadFrameEnergy
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice

/-! Two comparison frames for the same evolution agree at the quadratic scale. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open ScalarModel.BH Einstein
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub)

variable {c : Constants} {L b : ℕ → ℝ} {x y a : ℕ → Amp}
    {U : ℕ → Unitary completedHilbert completedHilbert}

/-- On the part of the label read by the occupation detector, the
amplitude difference has a fixed power gain. -/
theorem broad_transfer_band (hL : Tendsto L atTop atTop)
    (hx : ∀ n, Amplitude (x n)) (hy : ∀ n, Amplitude (y n))
    (h₁ : BroadTransfer (base c) completedSectors L a (broadFrameLabel c L x) U)
    (h₂ : BroadTransfer (base c) completedSectors L a (broadFrameLabel c L y) U) :
    ∀ᶠ n in atTop, let l := L n
      normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator (dilate l (x n - y n))) ≤ 4*l^(-1/8:ℝ) := by
  filter_upwards [broad_transfer_pair hL hx hy h₁ h₂,hL.eventually (broad_frame_separation c)]
    with n ⟨v,w,hv,hw,hv',hw',hDiff⟩ hsep
  exact hsep (hx n) (hy n) hv hw hv' hw' hDiff

/-- Transfer a quadratic response to the actual exit. The common
incident frame can include other impulses and signed waits. -/
theorem broad_frame_response {z : ℕ → Amp} {R : ℕ → Canonical.BH.RegularFlow.Phase}
    (hL : Tendsto L atTop atTop) (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    (hx : MiddleInput (fun _ => 1) (fun n => x n - z n))
    (hy : MiddleInput (fun _ => 1) (fun n => y n - z n))
    (hBand : ∀ᶠ n in atTop, let l := L n
      normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator (dilate l (x n - y n))) ≤ 4*l^(-1/8:ℝ))
    (h : Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (y n - z n))) - R n) atTop (𝓝 0)) :
    Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (x n - z n))) - R n) atTop (𝓝 0) := by
  have hxy : MiddleInput (fun _ => 1) (fun n => x n - y n) := by
    simpa only [sub_sub_sub_cancel_right] using broad_input_sub hx hy
  have h0 := (broad_frame_energy_limit hL hb hxy hBand).add h
  rw [zero_add] at h0
  refine h0.congr (fun n => ?_)
  have hE {f : ℕ → Amp} (hf : MiddleInput (fun _ => 1) f) :
      X 0 (toEnergy c (((b n)^2)⁻¹ • f n)) := by
    have hv := broad_input_smul hf (fun j => ((b j)^2)⁻¹)
    exact (newton_energy_label c 0 (hv.valid n) (hv.weighted n 1)).1
  have hSub : toEnergy c (((b n)^2)⁻¹ • (x n - y n)) =
      toEnergy c (((b n)^2)⁻¹ • (x n - z n)) - toEnergy c (((b n)^2)⁻¹ • (y n - z n)) := by
    rw [← show x n - z n - (y n - z n) = x n - y n from sub_sub_sub_cancel_right ..,smul_sub]
    funext k
    exact smul_sub _ _ _
  rw [hSub,coordinates_sub (hE hx) (hE hy)]
  abel

end QG.Scalar.Dynamics.Radiation
