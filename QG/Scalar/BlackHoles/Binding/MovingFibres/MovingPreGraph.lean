import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation

/-! Ordinary kinetic graph control on the ambient moving completion before installation. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.MovingPreGraph

open MovingShiftGraph (HeadBand oldWeight)
open MovingVacancyGeometry (oldStrip lateStrip)
open MovingPhysicalLevels (head_eq physicalIntertwining reads)
open private graph_of_chain_and_copies index_le_oldWeight index_le_r from
  QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {P Q : ℕ → Op x.H} {lower : ℕ → ℝ}

/-- The maximal ordinary energy power domains are controlled in both directions
by the physical completion of the old and late heads. -/
theorem unitary_graph (D : MovingPhysicalInstallation.Data p P Q lower)
    (old : HeadBand x (fun j v => P j v) oldWeight)
    (late : HeadBand x (fun j v => Q j v) r) :
    GraphControl x.F.energy (MovingCompletion.unitary D.completion) ∧
      GraphControl x.F.energy (MovingCompletion.unitary D.completion).symm := by
  let oldActions := physicalIntertwining p .old lower D.oldHeads D.oldApart
  let lateActions := physicalIntertwining p .late lower D.lateHeads D.lateApart
  have hOld : HeadBand x (fun j v => D.old.level 0 j v) oldWeight :=
    ⟨old.lower, old.upper, old.lower_pos, old.lower_le_upper, fun j v => by
      rw [head_eq p .old lower D.oldHeads D.oldApart]
      exact old.fixes j v⟩
  have hLate : HeadBand x (fun j v => D.late.level 0 j v) r :=
    ⟨late.lower, late.upper, late.lower_pos, late.lower_le_upper, fun j v => by
      rw [head_eq p .late lower D.lateHeads D.lateApart]
      exact late.fixes j v⟩
  obtain ⟨hv, hva⟩ := MovingHeadGraph.head_graph D.completion hOld hLate
  obtain ⟨lo, hi, hlo, _, bands⟩ := MovingVacancyGeometry.weights p
  have h₁ : PhysicalBindingShiftGraph.TwoSidedOrdinaryGraph (x := x) D.old.shift :=
    graph_of_chain_and_copies (D.old.chain oldActions) oldWeight index_le_oldWeight hOld
      (oldStrip p) (fun j k => MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (.oldCopy j k))
      (reads p .old lower D.oldHeads D.oldApart) hlo
      (fun j => ⟨(bands j).1, (bands j).2.1⟩)
  have h₂ : PhysicalBindingShiftGraph.TwoSidedOrdinaryGraph (x := x) D.late.shift :=
    graph_of_chain_and_copies (D.late.chain lateActions) r index_le_r hLate
      lateStrip (fun j k => MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (.lateCopy j k))
      (reads p .late lower D.lateHeads D.lateApart) hlo (fun j => (bands j).2.2)
  exact BindingCompletionGraph.completion_graph (MovingCompletion.completion D.completion)
    hv hva h₁ h₂

end QG.Scalar.Binding.MovingPreGraph
