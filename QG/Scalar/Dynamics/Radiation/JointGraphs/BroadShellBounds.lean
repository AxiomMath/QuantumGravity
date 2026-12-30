import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadCenter
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadLowCenter
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadStageLog

/-! The path prices used to sum the paired forms. At each fixed order
all bounds are uniform over the signed segment and over the retained shells. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

/-- Uniform input to both power estimates. -/
structure BroadShellBounds (w : SplittingWindows N c) (l : ℝ) (y : Amp)
    (p : ℕ) (A : ℝ) : Prop where
  one : 1 ≤ A
  charge : ∀ B t : ℝ, normAmp (weightAmp (labelWeight (p+1))
    (Complex.I • weightAmp (newtonChargeWeight c l B t) (toAmp c y))) ≤ A
  shell : ∀ i, idealColourCutRadius w i ≤ l^32 →
    let s := idealColourCutRadius w i
    let d := normAmp (idealColourLocalCenter w i (dilate l (l • toAmp c y)))
    w.J i ≤ A ∧ wickVertexDyadicStageLength (w.J i) ≤ A ∧
      (1+6*l/s)^(p+p+1+3)*d ≤ l*A ∧ d ≤ l*Real.sqrt (l/s)*A

/-- The inverse half weight in `sp:II:dy:extra-weight`, and its positive orders on the
comoving amplitude. -/
def BroadExtra (c : Constants) (L : ℕ → ℝ) (t : ℝ) (y : ℕ → ℝ → Amp) : Prop :=
  ∃ D : ℕ → ℕ → ℝ, (∀ m, subpower atTop (fun n => Real.log (L n)) (D m) 0) ∧
    ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, ∀ m : ℕ,
      let f := toAmp c (y n s)
      let g := weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) f
      xNorm m (y n s) ≤ D m n ∧
      normAmp (weightAmp (fun k => (1+‖k‖)^m) f) ≤ D m n ∧
      Amplitude g ∧ normAmp g ≤ D m n

end QG.Scalar.Dynamics.Radiation
