import QG.Scalar.Integration.Operations.RuleInstallation
import QG.Scalar.Integration.Operations.InstalledMenu

/-! Combine protocol policies and their native tables at the public command. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel Canonical Canonical.Admission Witness

variable {c : Constants} {x : Realized c} {I : Type*}

namespace RequestPolicy

/-- Dispatch depends on the public command. Within a command the local
policy sees the original stock, background and history. -/
def dispatch (owner : Command → I) (P : I → RequestPolicy x) : RequestPolicy x where
  admits k := (P (owner k)).admits k
  single := (P (owner _)).single
  presentation := (P (owner _)).presentation

theorem dispatch_answer (owner : Command → I) (P : I → RequestPolicy x)
    (k : Command) (b : Label) (ρ : State x.H) (u : Record) :
    (dispatch owner P).answer k b ρ u = (P (owner k)).answer k b ρ u := by
  cases h : (P (owner k)).answer k b ρ u with
  | none => exact (dispatch owner P).answer_none.mpr ((P (owner k)).answer_none.mp h)
  | some r => exact (dispatch owner P).answer_some.mpr ((P (owner k)).answer_some.mp h)

theorem observable_dispatch (owner : Command → I) (P : I → RequestPolicy x)
    (h : ∀ i, observable (P i).answer) : observable (dispatch owner P).answer := by
  intro Y _ _ V k b u hu
  simpa only [dispatch_answer] using h (owner k) Y V k b u hu

end RequestPolicy

/-- Each owner supplies its local decision data and the physical tables.
Availability belongs to the single combined registration. -/
structure CommandProgram (x : Realized c) where
  policy : RequestPolicy x
  measurable : observable policy.answer
  circuit : Command → Label → Record → ∀ H K : Hilbert, Option (Channel H K)
  circuitTable : ∀ k b u (H K : Hilbert) (V : Channel H K),
    circuit k b u H K = some V → Native.Index x → Channel H K
  visible : Command → Label → Record → ∀ K : Hilbert, Algebra K
  table : Command → Label → ∀ (K : Hilbert) (Y : Type) [MeasurableSpace Y]
    [StandardBorelSpace Y], Instrument x.H K Record Y → Native.Index x →
      Instrument x.H K Record Y

namespace CommandProgram

variable (owner : Command → I) (P : I → CommandProgram x)

/-- Install all commands in one common rule using their supplied tables
and circuit families. -/
def installation
    (h : ∀ r : Request x.H, x.θ.available r = true ↔ ∃ k, (P (owner k)).policy.admits k r) :
    (RequestPolicy.dispatch owner (fun i => (P i).policy)).Installation where
  circuit k := (P (owner k)).circuit k
  circuitTable k := (P (owner k)).circuitTable k
  visible k := (P (owner k)).visible k
  table k b K Y _ _ := (P (owner k)).table k b K Y
  measurable := RequestPolicy.observable_dispatch owner _ (fun i => (P i).measurable)
  available := h

variable (h : ∀ r : Request x.H, x.θ.available r = true ↔ ∃ k, (P (owner k)).policy.admits k r)

@[simp] theorem grant_iff {k : Command} {r : Request x.H} :
    (RequestPolicy.rule (installation owner P h)).grant k r ↔ (P (owner k)).policy.admits k r :=
  RequestPolicy.grant_iff _

/-- The combined grants use the owner's actual native family, so their
whole limits can be assembled without changing any request, stock or port. -/
theorem installed
    (uses : ∀ k (r : Request x.H), (P (owner k)).policy.admits k r →
      ∀ i, Nonempty (OperatedLimits.FiniteUse x r
        ((P (owner k)).table k r.background r.port r.outcome r.proposed) i))
    (limits : ∀ k (r : Request x.H), (P (owner k)).policy.admits k r →
      OperatedLimits.WholeLimit ((P (owner k)).table k r.background r.port r.outcome r.proposed)) :
    OperatedLimits.Installed (RequestPolicy.rule (installation owner P h)) := by
  intro k r hSelection
  have hGrant := (grant_iff owner P h).mp hSelection
  exact realizesFromWholeLimit (uses k r hGrant) (limits k r hGrant)

end CommandProgram

end QG.Scalar.Integration
