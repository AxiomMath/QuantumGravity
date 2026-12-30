import QG.Scalar.Integration.Operations.CommandGraphRegistration
import QG.Scalar.Integration.Operations.SignedOperating

/-! The signed operating pair and independent native programs on its two cuts. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Canonical Canonical.Admission Witness Boson QG.Approximation
open QG.Scalar.Geometry QG.Scalar.Scattering
open OperatedLimits (FiniteUse WholeLimit)

variable {c : Constants} {x : Realized c} {I : Type*}

namespace CommandProgram

/-- Physical evidence on the already selected table entry of each grant. -/
structure TableEvidence (owner : Command → I) (P : I → CommandProgram x) : Prop where
  uses : ∀ k (r : Request x.H), graph owner P k r → ∀ i,
    Nonempty (FiniteUse x r ((P (owner k)).table k r.background r.port r.outcome r.proposed) i)
  limit : ∀ k (r : Request x.H), graph owner P k r →
    WholeLimit ((P (owner k)).table k r.background r.port r.outcome r.proposed)

variable (owner : Command → I) (P : I → CommandProgram x)

theorem registeredRule_family (k : Command) (r : Request x.H)
    (i : Native.Index (registeredCut owner P)) :
    (registeredRule owner P).family k r i =
      (P (owner k)).table k r.background r.port r.outcome r.proposed (originalIndex i) := rfl

theorem TableEvidence.installed (h : TableEvidence owner P) :
    OperatedLimits.Installed (registeredRule owner P) :=
  registeredRule_installed owner P h.uses h.limit

end CommandProgram

section SignedPair

variable {Axs : WeightedAxes} {m k : ℕ → ℕ} {I₁ I₂ : Type*}
    (R : PriorRecipe c) (p : CutPlan R.factors.finalLaws Axs m)
    (q : CutPlan R.factors.stopLaws Axs k) (seedFinal seedStopped : OperatingData completedHilbert)
    {A : CollisionData}
    {pf : Packets (finalCut R.factors p seedFinal)}
    {ps : Packets (stoppedCut R.factors q seedStopped)}
    (hf : FullCollisionCoreBounds pf A) (hs : FullCollisionCoreBounds ps A)
    (tests : ∀ side, R.tests side)

local notation "baseLaws" =>
  signedOperatingPair R p q seedFinal seedStopped hf hs (fun _ _ => false) tests

/-- Install independent command graphs and their native tables on the
two cuts of one signed comparison, with the original fitted rows. -/
theorem registeredSignedCommandPair
    (ownerFinal : Command → I₁) (ownerStopped : Command → I₂)
    (P : I₁ → CommandProgram (finalCut R.factors p baseLaws.1))
    (Q : I₂ → CommandProgram (stoppedCut R.factors q baseLaws.2))
    (hP : CommandProgram.TableEvidence ownerFinal P)
    (hQ : CommandProgram.TableEvidence ownerStopped Q) :
    let available : CalibrationFit → Request completedHilbert → Bool
      | .final => commandAvailability (CommandProgram.graph ownerFinal P)
      | .stopped => commandAvailability (CommandProgram.graph ownerStopped Q)
    let laws := signedOperatingPair R p q seedFinal seedStopped hf hs available tests
    let x := finalCut R.factors p laws.1
    let y := stoppedCut R.factors q laws.2
    let pFinal : Packets x := ⟨pf.inject, pf.same, pf.others, pf.measure, pf.coarea⟩
    let pStopped : Packets y := ⟨ps.inject, ps.same, ps.others, ps.measure, ps.coarea⟩
    let ruleFinal : Rule x := CommandProgram.registeredRule ownerFinal P
    let ruleStopped : Rule y := CommandProgram.registeredRule ownerStopped Q
    RegisteredPair R.factors p q laws.1 laws.2 ∧
      GeneratorLaw pFinal A true ∧ GeneratorLaw pStopped A true ∧
      x.Q.readings = R.readings .final ∧ y.Q.readings = R.readings .stopped ∧
      OperatedLimits.Installed ruleFinal ∧ OperatedLimits.Installed ruleStopped := by
  intro available laws x y pFinal pStopped ruleFinal ruleStopped
  obtain ⟨hFit, hFinal, hStopped, hr, hs⟩ :=
    registeredSignedOperatingPair R p q seedFinal seedStopped hf hs available tests
  exact ⟨hFit, hFinal, hStopped, hr, hs, hP.installed, hQ.installed⟩

end SignedPair
end QG.Scalar.Integration
