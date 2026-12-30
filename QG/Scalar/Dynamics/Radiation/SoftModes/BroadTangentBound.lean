import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential

/-! Bounds for real growth and for smooth inputs in the amplitude equation. -/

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

open QG.Scalar.Geometry (amplitudeSpace amplitudePoint amplitudePoint_inner)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

local notation "ScreenOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- Uniform control of the real radial form and of the image of a fixed
smooth direction. The second norm also pays for a pure radial multiplier. -/
structure BroadTangentBound (R : ValidAmp → Amp) (M : ℝ) : Prop where
  valid : ∀ x, Amplitude (R x)
  radial : ∀ x : ValidAmp, |(pairAmp x.1 (R x)).re| ≤ M * normAmp x.1 ^ 2
  smooth : ∀ x : ValidAmp, Amplitude (weightAmp (labelWeight 2) x.1) →
    normAmp (R x) ≤ M * (normAmp x.1 + normAmp (weightAmp (labelWeight 2) x.1))

end QG.Scalar.Dynamics.Radiation
