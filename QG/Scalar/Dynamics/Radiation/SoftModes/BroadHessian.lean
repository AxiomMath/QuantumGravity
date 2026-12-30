import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadWeylLine
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadWeylCharge

/-! Exact commutators of the quadratic coefficient with displacements. -/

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

variable (c) in
/-- Translation by a smooth direction contributes one ordinary Stone
line and its Weyl scalar on the joint core. -/
def BroadHessian (f g : Amp) (A : EndJ) : Prop :=
  ∃ R : EndJ, BroadLine c g R ∧
    ∀ D : EndJ, (∀ v, (D v).1 = completedSectors.displacement f v.1) →
      A * D = D * (A + R + (((pairAmp f g).im : ℝ) : ℂ) • 1)

end QG.Scalar.Dynamics.Radiation
