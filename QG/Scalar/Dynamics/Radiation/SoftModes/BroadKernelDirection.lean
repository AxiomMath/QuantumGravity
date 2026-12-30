import QG.Scalar.Dynamics.Radiation.SoftModes.BroadHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadKernelSymbol
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! The amplitude direction of the displaced physical quadratic shell. -/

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

variable {l : ℝ} {f x : Amp}

/-- The signed comoving label before multiplication by the evolution rate. -/
def broadKernelDirection (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) (hl : 1 ≤ l) (hf : Amplitude f) (hx : Amplitude x) : Amp :=
  let h := zero_lt_one.trans_le hl
  dilate l⁻¹ ((-2*c.hbar) • idealColourVelocityPolar completedSectors c
    (newtonCubicBlock C w i) (dilate_valid h (line_valid hf l)) (dilate_valid h hx))

end QG.Scalar.Dynamics.Radiation
