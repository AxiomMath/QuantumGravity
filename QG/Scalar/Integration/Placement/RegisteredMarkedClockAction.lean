import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.Scattering.Transport.FieldPrincipalPlacement

/-! The original registered clock heads have scalar cut action on the
elementary carrier, using the placement displacement alone. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation Scattering

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) {J : ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- The full head sum, placement displacement and low-count identity
are tested on the same elementary fields and placement map. -/
theorem markedClockAction
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)
    (E : FieldPrincipalEnclosure d) {Q : ℕ → Op completedHilbert}
    (head : Q = (RegisteredClockBlocks.ofClock F p o d).Q F.placement.map) :
    FieldCutAction (elementaryInputs c).witness (fieldCutLevelSum Q) ∧
      FieldCutAction (elementaryInputs c).witness
        (unitaryOp (H := completedHilbert) F.placement.map - (1 : Op completedHilbert)) ∧
      ∀ v, finiteCount (elementaryInputs c).witness 2 v → F.placement.map v = v := by
  let Z := RegisteredClockBlocks.ofClock F p o d
  let U := F.placement.map
  obtain ⟨hPlace, hClock⟩ := E.principal
  have hHead : FieldCutAction (finalCut F p o) (fieldCutLevelSum Q) := by
    rw [head]
    refine FieldCutAction.levelSum_of_unitary_range (x := finalCut F p o)
      (Z.Q U) (Z.project U) (Z.apart U) U (fieldClockRange d) hClock hPlace ?_
    intro j v
    refine Z.on_Q U (p := fun w : completedHilbert.E => U w ∈ fieldClockRange d)
      (by rw [map_zero]; exact (fieldClockRange d).zero_mem) ?_ v
    intro hj u
    change U (U.symm (d.put j (Z.cut j u))) ∈ fieldClockRange d
    rw [U.apply_symm_apply]
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem ⟨j, hj⟩ ⟨Z.cut j u, rfl⟩)
  exact ⟨hHead, hPlace, E.low⟩

end QG.Scalar.Integration
