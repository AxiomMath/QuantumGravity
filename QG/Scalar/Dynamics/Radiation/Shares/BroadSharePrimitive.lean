import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePrimitive
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareCost

/-! The rotating part of the primitive and the complementary increment of a radial wait. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {f : ℕ → ℝ → Amp} {u : Amp} {v : ℕ → Amp}

/-- Signed change-of-coordinates primitive on entry and exit. -/
def broadSharePrimitive (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (B : Shear c) (k l : ℝ) (u : Amp) : Amp :=
  broadFreeDrift B l u + k • broadFreeRotation C w l u

/-- The radial wait has to supply this complementary difference, up to
a vanishing error in amplitude and smooth energy norms. -/
def broadShareComplement (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (k l T : ℝ) (u : Amp) : Amp :=
  (1-k) • (freeFlight T (broadFreeRotation C w l u) -
    broadFreeRotation C w l (freeFlight T u))

/-- Error in the coefficient itself, before multiplying by b². -/
def BroadCoefficientError (c : Constants) (y : ℕ → Amp) : Prop :=
  ∀ m, ClosingJetError c m y

end QG.Scalar.Dynamics.Radiation
