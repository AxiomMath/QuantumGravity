import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadControl
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow
import QG.Scalar.Dynamics.Radiation.Profiles.BroadLeading

/-! The pointwise joint comparison concerns the true global generator on
the laboratory column. The scalar, line and quadratic use its two actual profiles. -/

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

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

/-- The translated generator after subtracting the retained contacts.
On joint columns the remaining term, multiplied by the dilation, admits
joint approximations to any prescribed inverse power. -/
def BroadJointDefect (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ → ℕ) (b : Bool) (L : ℕ → ℝ) (y : ℕ → Amp)
    (G : ℕ → Spectrum completedHilbert) : Prop :=
  ∀ v : ℕ → CoreJ, Einstein.JointColumn Jc L (fun n => (v n).1) →
    ∀ P : ℕ → EndE,
    (∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadContactSum C w δ a (j n) b hl hf (P n)) →
    ∃ x : ℕ → completedHilbert.E,
      (∀ᶠ n in atTop,
        let T : Unitary completedHilbert completedHilbert :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
        Graph (G n).operator (T (v n).1) (T (x n))) ∧
      BroadApproxColumn Jc L (fun n => (L n:ℂ) •
        (x n - (P n (newtonJointToFree completedSectors c (v n))).1))

theorem BroadQuadraticLift.split {δ a l α : ℝ} {j : ℕ} {b : Bool} {y g : Amp} {A : EndJ}
    (h : BroadQuadraticLift C w δ a j b l y g α A) :
    ∃ P Q : EndE,
      (∃ (hl : 1 ≤ l) (hf : Amplitude (toAmp c y)), BroadContactSum C w δ a j b hl hf P) ∧
      BroadLinearPart c P Q α g ∧ ∀ v, (A v).1 = (Q (newtonJointToFree completedSectors c v)).1 := by
  obtain ⟨hl,hf,Q,⟨_,P,hP,hQ⟩,hA⟩ := h
  exact ⟨P,Q,⟨hl,hf,hP⟩,hQ,hA⟩

end QG.Scalar.Dynamics.Radiation
