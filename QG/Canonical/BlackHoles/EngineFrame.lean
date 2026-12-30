import QG.Canonical.BlackHoles.PoweredRequest
import QG.Witness.Frames
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Frame changes for Theorem 16(vi). Signed prices and a change of end frame of the full
powered run, including its armed blank. -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace QG.Canonical.BH.Driven
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Recognition QG.Witness

section Engine

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}
variable (Y : Engine E)

/-- The base price is signed and uses the entire base spectrum. The bounded
dial and control terms are evaluated on this same trajectory. -/
structure EngineBill (v : x.H.E) : Prop where
  balance : ∀ t ∈ Set.Icc 0 Y.stop,
    Integrable (fun e : ℝ => e) (Y.base.law (Y.atTime t v)) ∧
    rawMean Y.total (Y.atTime t v) = poweredBaseControl Y v t + Y.energyRead v t
  variation : BoundedVariationOn (Y.energyRead v) (Set.Icc 0 Y.stop)

theorem EngineBill.work {v : x.H.E} (bill : EngineBill Y v)
    (hstop : 0 ≤ Y.stop) {t : ℝ} (ht : t ∈ Set.Icc 0 Y.stop) :
    poweredWork Y v t = poweredBaseControl Y v t - poweredBaseControl Y v 0 := by
  have h₀ := (bill.balance 0 ⟨le_rfl, hstop⟩).2
  have hₜ := (bill.balance t ht).2
  unfold poweredWork
  linarith only [h₀, hₜ, poweredMean Y v t]

/-- Both lifts use the installed splits. The coordinates of the equipment
and dial remain attached to the apparatus in the moved frame. -/
structure EngineFrame (U : Unitary x.H x.H) where
  kit : Unitary E.kit.H E.kit.H
  engine : Unitary Y.H Y.H
  kitPair : ∀ v a, kit (E.kit.split.pair v a) = E.kit.split.pair (U v) a
  enginePair : ∀ v a, engine (Y.parts.pair v a) = Y.parts.pair (kit v) a

namespace EngineFrame

variable {Y} {U : Unitary x.H x.H} (A : EngineFrame Y U)

def trans {W : Unitary x.H x.H} (B : EngineFrame Y W) : EngineFrame Y (U.trans W) where
  kit := A.kit.trans B.kit
  engine := A.engine.trans B.engine
  kitPair v a := by
    change B.kit (A.kit (E.kit.split.pair v a)) = _
    rw [A.kitPair, B.kitPair]
    rfl
  enginePair v a := by
    change B.engine (A.engine (Y.parts.pair v a)) = _
    rw [A.enginePair, B.enginePair]
    rfl

def symm : EngineFrame Y U.symm where
  kit := A.kit.symm
  engine := A.engine.symm
  kitPair v a := by
    apply A.kit.injective
    rw [A.kit.apply_symm_apply, A.kitPair, U.apply_symm_apply]
  enginePair v a := by
    apply A.engine.injective
    rw [A.engine.apply_symm_apply, A.enginePair, A.kit.apply_symm_apply]

def total : Spectrum Y.H := (carriedPVM A.engine Y.total).spectral

def base : Spectrum Y.H := (carriedPVM A.engine Y.base).spectral

def schedule (t : ℝ) : Op E.kit.H := Recognition.carry A.kit (Y.schedule t)

def control : Op Y.H := Recognition.carry A.engine Y.control

def dialTick : Op Y.H := Recognition.carry A.engine (Y.parts.right.pull (tick Y.dial))

def installed : Iso x.H E.kit.H :=
  A.kit.toLinearIsometry.comp (E.install.comp U.symm.toLinearIsometry)

def receive (t : ℝ) : Iso x.H Y.H :=
  A.engine.toLinearIsometry.comp ((Y.atTime t).comp U.symm.toLinearIsometry)

/-- The inverse on the received range is the adjoint of the full isometry. -/
def decode (t : ℝ) : Between Y.H x.H := (A.receive t).toContinuousLinearMap.adjoint

theorem decode_receive (t : ℝ) (v : x.H.E) : A.decode t (A.receive t v) = v :=
  adjointIso (A.receive t) v

theorem decode_moved (t : ℝ) (z : Y.H.E) :
    A.decode t (A.engine z) = U ((Y.atTime t).toContinuousLinearMap.adjoint z) := by
  apply (ext_inner_left ℂ)
  intro v
  unfold decode
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    _ = ⟪Y.atTime t (U.symm v), z⟫_ℂ := A.engine.inner_map_map _ _
    _ = ⟪U.symm v, (Y.atTime t).toContinuousLinearMap.adjoint z⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right (Y.atTime t).toContinuousLinearMap (U.symm v) z).symm
    _ = _ := by rw [← U.inner_map_map (U.symm v), U.apply_symm_apply]

theorem install_pair (v : x.H.E) :
    A.installed (U v) = Recognition.carry A.kit (unitaryOp E.placed)
      (E.kit.split.pair (U v) (E.extras.pair E.vacuum E.frame.initial)) := by
  change A.kit (E.install (U.symm (U v))) = _
  rw [U.symm_apply_apply, E.supply, ← A.kitPair, carryAt]
  rfl

theorem receive_moved (t : ℝ) (v : x.H.E) :
    A.receive t (U v) = A.engine (Y.atTime t v) := by
  change A.engine (Y.atTime t (U.symm (U v))) = _
  rw [U.symm_apply_apply]

theorem receive_start (v : x.H.E) :
    A.receive 0 (U v) = Y.parts.pair (A.installed (U v)) Y.dial.state := by
  rw [A.receive_moved, poweredStart, Y.independent, A.enginePair]
  change _ = Y.parts.pair (A.kit (E.install (U.symm (U v)))) _
  rw [U.symm_apply_apply]

theorem time_evolution (t : ℝ) (v : Y.H.E) :
    A.total.bounded (forward 1 t) (A.engine v) = A.engine (Y.evolution t v) := by
  rw [Y.wait]
  exact (Spectral.transportBounded (carried A.engine Y.total) (forwardBB 1 t) v).symm

theorem base_on_pair (g : Lorentz)
    (ht : ∀ t v, U (x.wait t v) = x.C.V (g.L (-t, 0)) (U v))
    (t : ℝ) (v : x.H.E) (u : E.internal.E) (r : E.frame.body.E) (a : Y.dial.H.E) :
    A.base.bounded (forward 1 t)
        (Y.parts.pair (E.kit.split.pair (U v) (E.extras.pair u r)) a) =
      Y.parts.pair (E.kit.split.pair (x.C.V (g.L (-(c.length*t), 0)) (U v))
        (E.extras.pair (E.charges.bounded (forward 1 t) u)
          (E.frame.price.bounded (forward 1 t) r))) a := by
  rw [← A.kitPair, ← A.enginePair]
  change (carriedPVM A.engine Y.base).spectral.bounded (forward 1 t) (A.engine _) = _
  rw [← Spectral.transportBounded (carried A.engine Y.base) (forwardBB 1 t),
    poweredBaseAction, A.enginePair, A.kitPair, ht]

theorem total_graph (v w : Y.H.E) :
    Graph Y.total.operator v w ↔ Graph A.total.operator (A.engine v) (A.engine w) :=
  Spectral.transportGraph (carried A.engine Y.total) freqMeas v w

theorem base_graph (v w : Y.H.E) :
    Graph Y.base.operator v w ↔ Graph A.base.operator (A.engine v) (A.engine w) :=
  Spectral.transportGraph (carried A.engine Y.base) freqMeas v w

theorem total_law (t : ℝ) (v : x.H.E) :
    A.total.law (A.receive t (U v)) = Y.total.law (Y.atTime t v) := by
  rw [A.receive_moved]
  exact Spectral.transportLaw (carried A.engine Y.total) _

theorem base_law (t : ℝ) (v : x.H.E) :
    A.base.law (A.receive t (U v)) = Y.base.law (Y.atTime t v) := by
  rw [A.receive_moved]
  exact Spectral.transportLaw (carried A.engine Y.base) _

theorem dial_read (t : ℝ) (v : x.H.E) :
    (ev (A.receive t (U v)) A.dialTick).re = Y.energyRead v t := by
  rw [A.receive_moved]
  unfold EngineFrame.dialTick Engine.energyRead ev
  rw [carryAt, A.engine.inner_map_map]

theorem control_read (t : ℝ) (v : x.H.E) :
    (ev (A.receive t (U v)) A.control).re = (ev (Y.atTime t v) Y.control).re := by
  rw [A.receive_moved]
  unfold EngineFrame.control ev
  rw [carryAt, A.engine.inner_map_map]

theorem moved_balance {v : x.H.E} (bill : EngineBill Y v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 Y.stop) :
    let z := A.receive t (U v)
    Integrable (fun e : ℝ => e) (A.base.law z) ∧
    rawMean A.total z = rawMean A.base z + (ev z A.control).re + (ev z A.dialTick).re := by
  dsimp only
  unfold rawMean
  rw [A.total_law, A.base_law, A.control_read, A.dial_read]
  exact bill.balance t ht

theorem dial_trajectory (v : x.H.E) :
    (fun t => (ev (A.receive t (U v)) A.dialTick).re) = Y.energyRead v :=
  funext fun t => A.dial_read t v

end EngineFrame
end Engine

variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : System w f J F} {i : Bool} {R : ℝ}
variable {d : Mesh} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {O : Occupation B} {h : R ≥ O.first}
variable {ε C δ : ℝ} {Q : Plan M O i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r)

/-- The same concrete end action acts on the field, the installed kit,
and the full engine. Signed bills are available for every setting.
The quantitative variation cap is required on successful clock tests. -/
structure EngineTransport : Prop where
  means : PoweredMeanDomain V
  loaded : ∀ u : Letters.E, ‖u‖ = 1 → EngineBill V.engine (Q.incoming u)
  blank : EngineBill V.engine x.o
  successfulVariation : V.charge ε → ∀ u : Letters.E, ‖u‖ = 1 →
    eVariationOn (V.engine.energyRead (Q.incoming u)) (Set.Icc 0 V.engine.stop) ≤
      ENNReal.ofReal (R ^ (1 + ε))
  frames : ∀ a g, let U := Transport.endMove x a g
    (∀ t v, U (x.wait t v) = x.C.V (g.L (-t, 0)) (U v)) ∧
    U x.o = x.o ∧ Nonempty (EngineFrame V.engine U)

theorem engineStop_nonneg : 0 ≤ V.engine.stop := by
  have hR : 0 ≤ R := (zero_le_one.trans O.floor.le).trans h
  have hload : 0 ≤ loadTime R := by unfold loadTime; positivity
  linarith only [hload, V.engine.after.1]

namespace EngineFrame

variable {U : Unitary x.H x.H} (A : EngineFrame V.engine U)

/-- The event is transported on its full output carrier, before reading any
guide or prefix. History labels and the singleton outcome are intrinsic. -/
def instrument : Instrument x.H V.engine.H (ℕ × (ℕ → ℝ)) Unit :=
  reframe U A.engine (poweredInstrument V)

/-- The reference action is the given unitary on each register component,
with identity on the idle index. -/
def withIdle {H : Hilbert} (S : Type) [Countable S] (W : Unitary H H) :
    Unitary (joint H S) (joint H S) where
  toLinearEquiv :=
    { (amplify S (unitaryOp W)).toLinearMap with
      invFun := amplify S (unitaryOp W.symm)
      left_inv := fun v => lp.ext (funext fun j => W.symm_apply_apply (v j))
      right_inv := fun v => lp.ext (funext fun j => W.apply_symm_apply (v j)) }
  norm_map' := amplifyUnit W

theorem withIdle_apply {H : Hilbert} (S : Type) [Countable S] (W : Unitary H H)
    (v : (joint H S).E) (j : S) : withIdle S W v j = W (v j) := rfl

def idleInstrument (S : Type) [Countable S] :
    Instrument (joint x.H S) (joint V.engine.H S) (ℕ × (ℕ → ℝ)) Unit :=
  reframe (withIdle S U) (withIdle S A.engine) (extendInstrument S (poweredInstrument V))

theorem idle_probability (S : Type) [Countable S]
    (history : ℕ × (ℕ → ℝ)) (D : Set Unit) (ρ : State (joint x.H S)) :
    (((A.idleInstrument V S).event history D).probability (inFrame (withIdle S U) ρ)) =
      (((extendInstrument S (poweredInstrument V)).event history D).probability ρ) :=
  (rotatedMass (withIdle S U) (withIdle S A.engine) (pushed _ ρ) _).symm

theorem instrument_read (history : ℕ × (ℕ → ℝ)) (D : Set Unit)
    (ρ : State x.H) (T : Op V.engine.H) :
    (inFrame U ρ).read (((A.instrument V).event history D).pull (Recognition.carry A.engine T)) =
      ρ.read (((poweredInstrument V).event history D).pull T) := by
  unfold instrument
  rw [show ((reframe U A.engine (poweredInstrument V)).event history D) =
    rotateEvent U A.engine ((poweredInstrument V).event history D) from rfl,
    rotatedRead U A.engine (pushed U ρ)]
  congr 2
  apply ContinuousLinearMap.ext
  intro v
  change A.engine.symm (Recognition.carry A.engine T (A.engine v)) = _
  rw [carryAt, A.engine.symm_apply_apply]

theorem prefix_read (history : ℕ × (ℕ → ℝ)) (v : x.H.E) (hv : ‖v‖ = 1)
    (y : ℝ) (X : Op (V.read.d.H (Q.tape.through y))) :
    (inFrame U (Density.pure v hv)).read (((A.instrument V).event history Set.univ).pull
      (Recognition.carry A.engine (V.line.deliver V.engine.stop (V.read.d.past y X)))) =
      ev (V.engine.atTime V.engine.stop v) (V.line.deliver V.engine.stop (V.read.d.past y X)) := by
  rw [A.instrument_read]
  exact poweredRequestRead V (0 : Label) history (hv := hv) _

end EngineFrame

end QG.Canonical.BH.Driven
