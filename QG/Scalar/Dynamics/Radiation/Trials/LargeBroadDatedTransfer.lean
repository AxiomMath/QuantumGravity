import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcPaths
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourComparison

/-! Broad transfer at any selected date on a reached opening arc. -/

noncomputable section

open Filter Set
open scoped Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x : ℕ → Amp}

variable {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {j : ℕ → ℕ}

/-- Compare the actual dated raw flow between the entrance and dated
frames on the same opening arc. -/
theorem broad_arc_transfer (Y : NewtonRows Z visible Ec δ a) {i : Bool} {f : ℕ → ℝ → Amp}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hj : Tendsto j atTop atTop)
    (hRad : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(102/100:ℝ))
    (hx : BroadEntry c L b x) (hf : OpeningArc C Z.window δ a j i L x f)
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ uIcc 0 1) :
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => f n (t n)))
      (fun n => (broadRawGroup Y true i (j n)).flow ((-1/c.hbar)*t n)) := by
  obtain ⟨labels,g,α,θ,V,hV,hSol,_⟩ := broad_arc_paths Y hF hPay hδ ha hL hb hj hx hf
  have hComparison := broad_colour_comparison_at Y hF hL hj hRad hδ ha labels hV
    (hSol.mono fun _ hn => ⟨hn.1,hn.2.2⟩) (hSol.mono fun _ hn => hn.2.1)
    (fun n => broadRawGroup Y true i (j n)) t ht
  let y (n : ℕ) (s : ℝ) := toEnergy c (f n s)
  have hTransfer : BroadTransfer (base c) completedSectors L
      (fun n => broadLabel c (L n) (y n) 0) (broadFrameLabel c L (fun n => f n (t n)))
      (fun n => (broadRawGroup Y true i (j n)).flow ((-1/c.hbar)*t n)) :=
    ⟨_,hComparison⟩
  refine hTransfer.congr (.of_forall fun n => ?_) (.of_forall fun _ => rfl)
    (.of_forall fun _ _ => rfl)
  exact congrArg (fun z : Amp => L n • toAmp c (toEnergy c z)) (hf.start n)

end QG.Scalar.Dynamics.Radiation
