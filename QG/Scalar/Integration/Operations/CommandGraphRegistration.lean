import QG.Scalar.Integration.Operations.CommandDispatch

/-! Install availability from the selected command graph on the same cut.
The finite instrument tables are transported using their original level settings. -/

noncomputable section

namespace QG.Scalar.Integration
open MeasureTheory ScalarModel Canonical Canonical.Admission Witness
open OperatedLimits (FiniteUse WholeLimit)

variable {c : Constants} {x : Realized c} {I : Type*}

/-- Only availability and the corresponding operation are updated. The
continuum carrier, finite laws and embeddings are definitionally shared. -/
def cutWithCommandGraph (x : Realized c) (G : Command → Request x.H → Prop) :
    Realized c where
  C := x.C
  θ := { x.θ with available := commandAvailability G }
  Q := { x.Q with
    operation := fun r => if commandAvailability G r then some r.proposed else none
    implements := fun _ => rfl }

/-- Read a level of the updated cut in the original finite grid. -/
def originalIndex {G : Command → Request x.H → Prop}
    (i : Native.Index (cutWithCommandGraph x G)) : Native.Index x :=
  ⟨i.bg, i.bs, i.level⟩

@[simp] theorem originalIndex_site {G : Command → Request x.H → Prop}
    (i : Native.Index (cutWithCommandGraph x G)) : (originalIndex i).site = i.site := rfl

def finiteUse_onCommandGraph {G : Command → Request x.H → Prop}
    {r : Request x.H} {whole : Native.Family x r} {i : Native.Index (cutWithCommandGraph x G)}
    (u : FiniteUse x r whole (originalIndex i)) :
    FiniteUse (cutWithCommandGraph x G) r (fun j => whole (originalIndex j)) i :=
  ⟨u.stock, u.prepared, u.trace, u.registration⟩

theorem wholeLimit_onCommandGraph {G : Command → Request x.H → Prop}
    {r : Request x.H} {whole : Native.Family x r} (h : WholeLimit whole) :
    WholeLimit (x := cutWithCommandGraph x G) (r := r) (fun j => whole (originalIndex j)) := by
  intro ε hε bg bs
  obtain ⟨g, s, e⟩ := h ε hε bg bs
  exact ⟨g, s, fun level hg hs => e level hg hs⟩

namespace CommandProgram

variable (owner : Command → I) (P : I → CommandProgram x)

/-- The complete availability graph is determined before creating the
updated cut. -/
def graph (k : Command) (r : Request x.H) : Prop :=
  (P (owner k)).policy.admits k r

abbrev registeredCut := cutWithCommandGraph x (graph owner P)

/-- Use the original decision and circuits with the original grid coordinates. -/
def onRegisteredCut (i : I) : CommandProgram (registeredCut owner P) where
  policy := ⟨(P i).policy.admits, (P i).policy.single, (P i).policy.presentation⟩
  measurable := (P i).measurable
  circuit := (P i).circuit
  circuitTable k b u H K V hc j := (P i).circuitTable k b u H K V hc (originalIndex j)
  visible := (P i).visible
  table k b K Y _ _ req j := (P i).table k b K Y req (originalIndex j)

def registeredInstallation :
    (RequestPolicy.dispatch owner (fun i => (onRegisteredCut owner P i).policy)).Installation :=
  installation owner (onRegisteredCut owner P) fun _ => commandAvailability_iff

def registeredRule : Rule (registeredCut owner P) :=
  RequestPolicy.rule (registeredInstallation owner P)

@[simp] theorem registeredRule_grant {k : Command} {r : Request x.H} :
    (registeredRule owner P).grant k r ↔ graph owner P k r :=
  grant_iff owner (onRegisteredCut owner P) _

theorem registeredRule_installed
    (uses : ∀ k (r : Request x.H), graph owner P k r →
      ∀ i, Nonempty (FiniteUse x r
        ((P (owner k)).table k r.background r.port r.outcome r.proposed) i))
    (limits : ∀ k (r : Request x.H), graph owner P k r →
      WholeLimit ((P (owner k)).table k r.background r.port r.outcome r.proposed)) :
    OperatedLimits.Installed (registeredRule owner P) :=
  installed owner (onRegisteredCut owner P) _
    (fun k r hg i => (uses k r hg (originalIndex i)).map finiteUse_onCommandGraph)
    (fun k r hg => wholeLimit_onCommandGraph (limits k r hg))

end CommandProgram

section PairedCuts

open Boson QG.Approximation

variable {A : WeightedAxes} {m k : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)} (p : CutPlan F.finalLaws A m)
  (q : CutPlan F.stopLaws A k) (o : OperatingData completedHilbert)
  (G : Command → Request completedHilbert → Prop)

theorem finalCut_withCommandGraph :
    cutWithCommandGraph (finalCut F p o) G = finalCut F p (withCommandGraph o G) := rfl

theorem stoppedCut_withCommandGraph :
    cutWithCommandGraph (stoppedCut F q o) G = stoppedCut F q (withCommandGraph o G) := rfl

end PairedCuts
end QG.Scalar.Integration
