import QG.Scalar.Dynamics.Radiation.Shares.BroadSharePrimitive
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion

/-! One-step obligations at the actual moving centres. Each pass can select its own meeting radius. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Recognition hiding duration
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {u : Amp} {v : ℕ → Amp} {B : Shear c}
    {X : Realized c} {f : Factors X} {S : Sectors X.H} {s : History}
    {P : (ℕ → Amp) → Prop}

/-- A signed turn at a reached input. The same global arcs describe
the physical motion on the incident ball and on joint columns. -/
def BroadShareTurn (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (f : Factors X) (S : Sectors X.H) (L : ℕ → ℝ)
    (P : (ℕ → Amp) → Prop) (x : ℕ → Amp) (sign : Bool) : Prop :=
    ∃ (y : ℕ → Amp) (j : ℕ → ℕ) (A : ℝ), 0 < A ∧
      (∀ᶠ n in atTop, r (j n) ≤ A*L n) ∧
      (∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ)) ∧
      BroadProfilePass C w δ a j sign L x y ∧ P y ∧
      BroadMotion X S L (broadFrameLabel c L x) (broadFrameLabel c L y)
        (fun _ => if sign then f.regular else f.regular.symm)

def BroadShareTurns (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (f : Factors X) (S : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → Amp) → Prop) : Prop :=
  ∀ {x}, P x → BroadEntry c L b x → ∀ sign : Bool,
    BroadShareTurn C w δ a f S L P x sign

/-- Free transport is subtracted before measuring the nonlinear
increment of a wait. The coefficient may vary with the scale. -/
def BroadShareWait (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (W : Windows) (δ a : ℝ) (f : Factors X) (S : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → Amp) → Prop) (x : ℕ → Amp) (u : Amp) (T : ℝ) : Prop :=
    ∃ y q : ℕ → Amp, P y ∧ BroadEntry c L b y ∧
      BroadMotion X S L (broadFrameLabel c L x) (broadFrameLabel c L y)
        (fun n => pulseRadialWait f (L n*T)) ∧
      MiddleInput (broadShareCost W δ a L b) q ∧
      BroadSmall b (fun n => y n - freeFlight T (x n) - (b n)^2 • q n) ∧
      BroadCoefficientError c (fun n => toEnergy c
        (q n - broadShareComplement C w (broadShare W δ a (L n) (b n)) (L n) T u))

def BroadShareWaits (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (W : Windows) (δ a : ℝ) (f : Factors X) (S : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → Amp) → Prop) : Prop :=
  ∀ {x u v}, P x → BroadShareExpansion c W δ a L b x u v → ∀ T : ℝ,
    BroadShareWait C w W δ a f S L b P x u T

/-- Only the exit of a closed list needs a ray gradient and the raw
time insertion. Its linear label is zero. -/
def BroadShareObservation (e : Canonical.Background X) (W : Windows) (δ a : ℝ)
    (f : Factors X) (S : Sectors X.H) (L b : ℕ → ℝ) (P : (ℕ → Amp) → Prop) : Prop :=
  ∀ {s y v}, closing c s → P y → BroadShareExpansion c W δ a L b y 0 v →
    FittedReturn e s b (fun n => toEnergy c (y n)) →
    let z := fun n => toEnergy c (y n)
    ∃ (g : ℕ → ℝ → Amp) (F : ℝ → Amp → ℝ),
      (∀ᶠ n in atTop, F (L n) 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
        HasDerivAt (fun u : ℝ => F (L n) (u • z n)) (2*(pairAmp (g n t) (z n)).re) t) ∧
      (∀ m : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1,
        ScalarModel.X m (g n t - t • z n) ∧ xNorm m (g n t - t • z n) ≤ K * |b n|^4) ∧
      BroadTimeSteps f S L b z (fun n => g n 1) (fun n => F (L n) (z n))

end QG.Scalar.Dynamics.Radiation
