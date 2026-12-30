import QG.Scalar.Integration.Operations.Arrays
import QG.Scalar.Integration.Registered
import QG.Canonical.Joint

/-! Use the two registrations on their own arrays. Their bounded
tests have a common count threshold whenever the two experiments
are tested together at a fixed design. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Integration
open ScalarModel Witness Boson Recognition QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert}

theorem RegisteredPair.stoppedFit (h : RegisteredPair F p q o s) :
    Canonical.StoppedFit (finalCut F p o) (registeredFactors F p o) := by
  obtain ⟨_, _, stopped, inject, _, _, _, _, _, _, wait, field, _⟩ := h
  exact ⟨stoppedCut F q s, LinearIsometryEquiv.refl ℂ _, stopped, inject, wait, field⟩

theorem RegisteredPair.fits (h : RegisteredPair F p q o s) :
    FullFit (finalCut F p o).Q.cutoff (finalCut F p o).C (finalCut F p o).Q.embed ∧
    FullFit (stoppedCut F q s).Q.cutoff (stoppedCut F q s).C (stoppedCut F q s).Q.embed := by
  obtain ⟨_, _, _, _, final, stopped, _⟩ := h
  exact ⟨final.comparisons.1, stopped.comparisons.1⟩

theorem RegisteredPair.bothTests (h : RegisteredPair F p q o s) :
    BothTests (finalCut F p o) ∧ BothTests (stoppedCut F q s) := by
  obtain ⟨_, _, _, _, final, stopped, _⟩ := h
  exact ⟨final.comparisons.2.2.1, stopped.comparisons.2.2.1⟩

theorem RegisteredPair.registrations (h : RegisteredPair F p q o s) :
    Transport.registers (finalCut F p o) ∧ Transport.registers (stoppedCut F q s) :=
  ⟨fittedRegisters h.fits.1, fittedRegisters h.fits.2⟩

theorem RegisteredPair.rectangles (h : RegisteredPair F p q o s) :
    Canonical.RecordMasks.Rectangles (finalCut F p o) ∧
      Canonical.RecordMasks.Rectangles (stoppedCut F q s) :=
  ⟨Canonical.RecordMasks.movingMasks _ h.fits.1 (measuredCut F.finalLaws p o),
    Canonical.RecordMasks.movingMasks _ h.fits.2 (measuredCut F.stopLaws q s)⟩

set_option maxHeartbeats 800000 in
theorem relativeEnergy (a : ℝ → ℂ) (v w : completedHilbert.E) :
    Graph ((stoppedCut F q s).D.energy.mult a) ((stoppedCut F q s).J v) ((stoppedCut F q s).J w) ↔
      Graph ((finalCut F p o).D.energy.mult a)
        ((finalCut F p o).J (F.relative.map v)) ((finalCut F p o).J (F.relative.map w)) :=
  F.relativeGraph ((MapLaws.energy F.maps).mult a) v w

end QG.Scalar.Integration
