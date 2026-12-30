import QG.Scalar.Dynamics.Einstein.MarkedWords.CutExpansion
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticlePull
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! `sp:II:dy:small-rotation`. The regular rotation tends strongly to the identity on the
tangent space. The moving quantum comparison retains its actual implementer in both
directions. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (TangentBound)

set_option autoImplicit false

def RotationLimit (R : ℕ → Tangent) : Prop :=
  (∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (R n)) ∧
    ∀ u, Amplitude u → Tendsto (fun n => normAmp ((R n).direct u - u)) atTop (𝓝 0)

def RotationCut (c : Constants) (L : ℕ → ℝ) (a g : ℕ → Amp)
    (U : ℕ → Unitary completedHilbert completedHilbert) : Prop :=
  ∃ R : ℕ → Tangent, RotationLimit R ∧ CutExpansion completedSectors c.hbar L
    (fun n => ((pulseLabFrame (base c) completedSectors (L n) (a n)).trans (U n)).trans
      (pulseLabFrame (base c) completedSectors (L n) (g n)).symm) R

/-- Agreement on displaced inputs of subpower price in every joint graph. -/
def RotationPrice (c : Constants) (L : ℕ → ℝ) (a : ℕ → Amp)
    (err : ℕ → completedHilbert.E → ℝ) : Prop :=
  ∀ v, JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
    ∀ p > (0:ℝ), ∀ᶠ n in atTop,
      err n (pulseLabFrame (base c) completedSectors (L n) (a n) (v n)) ≤ (L n)^(-p)

end QG.Scalar.Dynamics.Einstein
