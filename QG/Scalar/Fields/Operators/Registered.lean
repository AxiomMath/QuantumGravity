import QG.Scalar.Fields.Operators.Extension
import QG.Witness.BorelInstallation

/-! Field installation on the same Borel placement as the joint assignment. -/

noncomputable section
namespace QG.Scalar.Fields
open ScalarModel Witness Boson QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
  {M : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) M)
  (p : CutPlan h P m) (o : OperatingData completedHilbert)

def field : Field (h.registeredCut p o) :=
  fieldAt _ (lateShear c) completedSectors whiteBasis rfl

theorem registered_kick (z : Label) :
    (field h p o).W (amplitude c.hbar z) = (h.registeredCut p o).kick z :=
  (field h p o).extend z

theorem registered_action (f : Amp) (v : completedHilbert.E) :
    (field h p o).W f v =
      M.field ((lateShear c).W completedSectors whiteBasis f (M.field.symm v)) := rfl

theorem registered_ordinary {f : Amp} (hf : Amplitude f) :
    Stone ((field h p o).freeΦ f) (fun t => completedSectors.displacement (t • f)) :=
  (field h p o).ordinary f hf

/-- The ground state seen by the cut dynamics is independent of both maps. -/
theorem registered_ground (f : Amp) :
    let x := h.registeredCut p o
    x.J.symm ((field h p o).W f x.o) =
      (lateShear c).W completedSectors whiteBasis f completedSectors.vac := by
  change M.field.symm ((field h p o).W f completedSectors.vac) = _
  have hv : M.field completedSectors.vac = completedSectors.vac := h.field.1
  rw [registered_action, M.field.symm_apply_apply, M.field.symm_apply_eq.mpr hv.symm]

end QG.Scalar.Fields
