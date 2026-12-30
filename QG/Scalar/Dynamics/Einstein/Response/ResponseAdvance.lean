import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryWait
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareJet
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSteps
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePrimitive

/-! The common coefficient of a signed cut step. In the upper
range the radial motion contributes the complementary part of
the two-colour rotation. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

variable {c : Constants} {N : ℕ} {X : Realized c}

def responseIncrement (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (l T : ℝ) (u : Amp) : Amp :=
  let F := broadFreePrimitive C w (lateShear c) l
  freeFlight T (F u) - F (freeFlight T u)

def ResponseAdvance (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (f : Field X) (L b : ℕ → ℝ) (Jet : (ℕ → Amp) → Amp → (ℕ → Amp) → Prop)
    (x : ℕ → Amp) (u : Amp) (v : ℕ → Amp) (z : Label) (T : ℝ) : Prop :=
  let p := u + amplitude c.hbar z
  ∃ y q : ℕ → Amp, Jet y (freeFlight T p) q ∧ ResponseStep f L b x z T y ∧
    Tendsto (fun n => xNorm 0 (toEnergy c
      (q n - (freeFlight T (v n) + responseIncrement C w (L n) T p)))) atTop (𝓝 0)

def ResponseShareWait (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (W : Windows) (δ a : ℝ) (f : Factors X) (S : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → Amp) → Prop) (x : ℕ → Amp) (u : Amp) (T : ℝ) : Prop :=
  ∃ y q : ℕ → Amp, P y ∧ BroadEntry c L b y ∧
    BroadTransfer X S L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => pulseRadialWait f (L n*T)) ∧
    MiddleInput (broadShareCost W δ a L b) q ∧
    BroadSmall b (fun n => y n - freeFlight T (x n) - (b n)^2 • q n) ∧
    Tendsto (fun n => xNorm 0 (toEnergy c
      (q n - broadShareComplement C w (broadShare W δ a (L n) (b n)) (L n) T u))) atTop (𝓝 0)

end QG.Scalar.Fields
