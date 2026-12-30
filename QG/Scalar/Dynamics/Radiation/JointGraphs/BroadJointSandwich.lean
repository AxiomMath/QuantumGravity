import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointDefect
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawGroup

/-! A joint-core model for the two faces of the registered physical shell. -/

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


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

/-- A middle operator with its exact translation on the joint fluctuation core.
Dividing by L² leaves a controlled coefficient. -/
structure BroadJointCubic (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ → ℕ) (L : ℕ → ℝ) (y : ℕ → Amp) (A : ℕ → EndJ) : Prop where
  controlled : BroadControlled Jc L (fun n => (L n:ℂ)⁻¹^2 • A n)
  translates : ∀ᶠ n in atTop, ∀ v : CoreJ,
    let U : Unitary completedHilbert completedHilbert := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    ∃ h : U v.1 ∈ (idealColourEnergyPower completedSectors c).domain,
      newtonCubicShell C w (i n) ⟨U v.1,h⟩ = U (A n v).1

/-- Approximate the physical multiplier at each prescribed order,
retaining the very same free-core Taylor contact at every order. -/
def BroadJointSandwich (c : Constants) (L : ℕ → ℝ) (y : ℕ → Amp)
    (H : ℕ → Op completedHilbert)
    (A : ℕ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))
    (F : ℕ → Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)) : Prop :=
  let J := completedSectors.jointEnergy c.hbar 1
  ∀ k : ℕ, 2 ≤ k → ∃ P : ℕ → Module.End ℂ (movingEnergyCore J), BroadControlled J L P ∧
    (∀ v : ℕ → movingEnergyCore J, JointColumn J L (fun n => (v n).1) →
      ∀ᶠ n in atTop,
        let U : Unitary completedHilbert completedHilbert := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
        ‖H n (U (v n).1) - U (P n (v n)).1‖ ≤ L n^(-(k:ℝ))) ∧
    ∀ v : ℕ → movingEnergyCore J, JointColumn J L (fun n => (v n).1) →
      JointColumn J L (fun n => (L n:ℂ) • (((P n*A n*P n) (v n)).1 -
        (F n (newtonJointToFree completedSectors c (v n))).1))

/-- One shell of the actual masked series at the physical energy ceiling. -/
def broadMaskedShell (Y : NewtonRows Z visible E₀ δ a) (l : ℝ) (j i : ℕ) : Op completedHilbert :=
  Y.mask j i * Z.window.datedShell completedSectors (Y.U (2*l^(201/200:ℝ))) i * Y.mask j i

end QG.Scalar.Dynamics.Radiation
