import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Integration.Registered

/-! Install the same grant graph in the prescription and the deterministic
rule. The graph is specified on the carrier before creating the cut. -/

noncomputable section

namespace QG.Scalar.Integration
open ScalarModel Witness Boson QG.Approximation Canonical.Admission

def commandAvailability {H : Hilbert} (G : Command → Request H → Prop) (r : Request H) : Bool :=
  @decide (∃ k, G k r) (Classical.propDecidable _)

@[simp] theorem commandAvailability_iff {H : Hilbert} {G : Command → Request H → Prop}
    {r : Request H} : commandAvailability G r = true ↔ ∃ k, G k r := by
  simp [commandAvailability]

def withCommandGraph {H : Hilbert} (o : OperatingData H) (G : Command → Request H → Prop) :
    OperatingData H :=
  { o with available := commandAvailability G }

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (G : Command → Request completedHilbert → Prop)

theorem finalCut_available (r : Request completedHilbert) :
    (finalCut F p (withCommandGraph o G)).θ.available r = true ↔ ∃ k, G k r :=
  commandAvailability_iff

theorem stoppedCut_available (q : CutPlan F.stopLaws P k) (r : Request completedHilbert) :
    (stoppedCut F q (withCommandGraph o G)).θ.available r = true ↔ ∃ k, G k r :=
  commandAvailability_iff

variable {H : Hilbert}

def GrantGraph.Single (G : Command → Request H → Prop) : Prop :=
  ∀ {k r s}, G k r → G k s → r.background = s.background → r.stock = s.stock →
    r.history = s.history → r = s

def GrantGraph.Presentation (G : Command → Request H → Prop) : Prop :=
  ∀ {k r} (σ : State H), SameState r.stock σ → (G k {r with stock := σ} ↔ G k r)

def GrantGraph.policy {x : Realized c} (G : Command → Request x.H → Prop)
    (hS : GrantGraph.Single G) (hP : GrantGraph.Presentation G) : RequestPolicy x :=
  ⟨G, hS, hP⟩

theorem finalPolicyAvailable {hS : GrantGraph.Single G} {hP : GrantGraph.Presentation G}
    (r : Request completedHilbert) :
    (finalCut F p (withCommandGraph o G)).θ.available r = true ↔
      ∃ k, (GrantGraph.policy (x := finalCut F p (withCommandGraph o G)) G hS hP).admits k r :=
  finalCut_available p o G r

theorem stoppedPolicyAvailable (q : CutPlan F.stopLaws P k)
    {hS : GrantGraph.Single G} {hP : GrantGraph.Presentation G}
    (r : Request completedHilbert) :
    (stoppedCut F q (withCommandGraph o G)).θ.available r = true ↔
      ∃ k, (GrantGraph.policy (x := stoppedCut F q (withCommandGraph o G)) G hS hP).admits k r :=
  stoppedCut_available o G q r

end QG.Scalar.Integration
