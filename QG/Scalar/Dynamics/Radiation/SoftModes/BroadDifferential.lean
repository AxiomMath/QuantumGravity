import QG.Scalar.Dynamics.Radiation.SoftModes.BroadKernelDirection
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadHessian

/-! Smooth amplitude paths and real Hamiltonian differentials at a fixed scale. -/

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

/-- Continuity in all the amplitude norms needed for the joint core. -/
structure BroadSmoothCurve (I : Set ℝ) (p : ℝ → Amp) : Prop where
  valid : ∀ s ∈ I, Amplitude (p s)
  weighted : ∀ s ∈ I, ∀ m, Amplitude (weightAmp (labelWeight m) (p s))
  continuous : ContinuousOn (fun s => ampLp (p s)) I
  continuousWeighted : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (p s))) I

/-- The imaginary pairing with the image is symmetric. The coefficient
acts on every continuous path of screened amplitudes at the fixed scale. -/
structure BroadDifferential (I : Set ℝ) (R : ℝ → ValidAmp → Amp) : Prop where
  curve : ∀ x : ℝ → ValidAmp, ContinuousOn (fun s => ampLp (x s).1) I →
    BroadSmoothCurve I (fun s => R s (x s))
  symmetry : ∀ s ∈ I, ∀ x z : ValidAmp,
    (pairAmp z.1 (R s x)).im = (pairAmp x.1 (R s z)).im

/-- The two possible insertions in an ordered product of Stone lines. -/
def broadProductDirection (p q : Amp) (x : ValidAmp) : Amp :=
  (2*(pairAmp x.1 p).im) • q + (2*(pairAmp x.1 q).im) • p

/-- The comoving coefficient of the additive occupation charge. -/
def broadChargeDirection (c : Constants) (l B t : ℝ) (x : ValidAmp) : Amp :=
  Complex.I • weightAmp (newtonChargeWeight c l B t) x.1

variable (c) in
/-- The differential of the fixed-scale physical Hamiltonian before the
signed evolution factor. -/
def BroadHessianAt (R : ValidAmp → Amp) (A : EndJ) : Prop :=
  ∀ x : ValidAmp, (∀ m, Amplitude (weightAmp (labelWeight m) x.1)) →
    BroadHessian c x.1 (R x) A

end QG.Scalar.Dynamics.Radiation
