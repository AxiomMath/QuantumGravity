import QG.Canonical.ChargeCeilings
import QG.Canonical.CommonAdmission
import QG.Canonical.BlackHoles.LogicalStock
import QG.Canonical.Native
import QG.Canonical.BlackHoles.PoweredRequest

/-! Engine conditions for Theorem 16(vi). Each finite native oscillator is used in the same
autonomous engine, on both the load and the armed blank. -/

noncomputable section
open MeasureTheory
namespace QG.Canonical.BH.Driven
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open QG.Recognition QG.Witness

section Engine

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The field factor of the free generator uses the native wait.
The other terms of the coupled Hamiltonian are the actual equipment,
dial tick and compressed control of the installed engine. -/
structure NativeEngine (Y : Engine E) (j : Native.Index x) where
  base : Spectrum Y.H
  sum : ∀ t v a z,
    base.bounded (forward 1 t) (Y.parts.pair (E.kit.split.pair v a) z) =
      Y.parts.pair (E.kit.split.pair (j.wait (c.length*t) v)
        (E.kit.A.bounded (forward c.hbar (c.length*t)) a)) z
  total : Spectrum Y.H
  aut : ∀ v w, Graph total.operator v w ↔ Graph base.operator v
    (w - Y.parts.right.pull (tick Y.dial) v - Y.control v)
  evolution : ℝ → Unitary Y.H Y.H
  wait : ∀ t v, evolution t v = total.bounded (forward 1 t) v

namespace NativeEngine

variable {Y : Engine E} {j : Native.Index x} (F : NativeEngine Y j)

def atTime (t : ℝ) : Iso x.H Y.H := (F.evolution t).toLinearIsometry.comp Y.start

def work (v : x.H.E) (t : ℝ) : ℝ :=
  let P := Y.parts.right.pull (tick Y.dial)
  (ev (F.atTime 0 v) P).re - (ev (F.atTime t v) P).re

def instrument : Instrument x.H Y.H Admission.Record Unit :=
  channelFamily (fun _ => inclusionChannel (F.atTime Y.stop)) (fun _ _ => measurable_const)

theorem instrument_pull (history : Admission.Record) (T : Op Y.H) :
    (F.instrument.event history Set.univ).pull T = isometry (F.atTime Y.stop) T := by
  unfold instrument
  rw [channelPull]
  let W := (F.atTime Y.stop).toContinuousLinearMap
  change (sandwich W + sandwich (0 : Between x.H Y.H)) T = _
  rw [add_apply, sandwichZero, add_zero]
  rfl

end NativeEngine

/-- The finite charge comparison is at a fixed symmetric spectral ceiling. -/
def signedCeiling {H : Hilbert} (A : Spectrum H) (z : H.E) (L : ℝ) : ℝ :=
  (ev z (A.bounded (fun e => (ChargeCeilings.Kind.signed.cap L e : ℂ)))).re

end Engine

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {F : Barrier}
  {f : Factors x} {B : System w f J F} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {A : Occupation B} {i : Bool} {R : ℝ}
  {d : Mesh} {h : R ≥ A.first} {ε C δ : ℝ}
  {Q : Plan M A i h d ε C δ} {z : Q.Settings}

variable (Q) in
/-- The blank and the full logical unit ball run on the same family. -/
def nativeInputs : Set x.H.E :=
  insert x.o (Q.incoming '' Metric.closedBall 0 1)

variable (V : Run Q z)

def poweredMixedState (ρ : Density Letters.E) (t : ℝ) : Density V.engine.H.E :=
  LogicalStock.enter (V.engine.atTime t) (LogicalStock.enter Q.incoming ρ)

def poweredMixedTotalLaw (ρ : Density Letters.E) : Measure ℝ :=
  LogicalStock.law V.engine.total (poweredMixedState V ρ 0)

def poweredMixedDialRead (ρ : Density Letters.E) (t : ℝ) : ℝ :=
  ((poweredMixedState V ρ t).read (V.engine.parts.right.pull (tick V.engine.dial))).re

/-- The installed autonomous request on the entire logical density. -/
def poweredMixedRequest (background : Label) (history : Admission.Record)
    (ρ : Density Letters.E) : Request x.H :=
  { poweredBlankRequest V background history with
    stock := LogicalStock.enter Q.incoming ρ
    peak := firstMoment (poweredMixedTotalLaw V ρ) id
    work := poweredMixedDialRead V ρ 0 - poweredMixedDialRead V ρ V.engine.stop }

def nativeTerminal (history : Admission.Record)
    (N : ∀ j : Native.Index x, NativeEngine V.engine j)
    (I : Native.Index x → Instrument x.H V.engine.H Admission.Record Unit) : Prop :=
  ∀ j D T, ((I j).event history D).pull T = ((N j).instrument.event history D).pull T

def nativeConvergence (N : ∀ j : Native.Index x, NativeEngine V.engine j) : Prop :=
  ∀ L : ℝ, ∀ η > (0 : ℝ), Native.EventuallyBoth fun j =>
    ∀ t ∈ Set.Icc 0 V.engine.stop, ∀ v ∈ nativeInputs Q,
      ‖(N j).atTime t v - V.engine.atTime t v‖ < η ∧
      |signedCeiling (N j).total ((N j).atTime t v) L -
        signedCeiling V.engine.total (V.engine.atTime t v) L| < η ∧
      |(N j).work v t - poweredWork V.engine v t| < η

/-- Choose the hardware family before the requests and compare at every
fixed ceiling after the two native counts on that family. -/
def NativePowered (history : Admission.Record) (G : Native.Grant x) : Prop :=
  ∃ N : ∀ j : Native.Index x, NativeEngine V.engine j,
    G (poweredBlankRequest V 0 history) (nativeTerminal V history N) ∧
    (∀ u : Letters.E, ∀ hu : ‖u‖ = 1,
      G (poweredLoadedRequest V 0 history u hu) (nativeTerminal V history N)) ∧
    (∀ ρ : Density Letters.E, Integrable id (poweredMixedTotalLaw V ρ) ∧
      G (poweredMixedRequest V 0 history ρ) (nativeTerminal V history N)) ∧
    nativeConvergence V N

end QG.Canonical.BH.Driven
