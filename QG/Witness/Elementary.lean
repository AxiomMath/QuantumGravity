import QG.Witness.Assignments
import QG.Approximation.GramKernels.TwoPlacements
import QG.Construction.Stages
import QG.Cutoffs.Applications

/-! Theorem 2 at every positive pair. Fix the axes once, choose the
bands and registration for the given dynamics and then construct the
single series. Its regulator, placement and comparisons enter x together. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction QG.Approximation Cutoffs Boson

variable {c : Constants} {M : Identification completedHilbert}

def axesAt (c : Constants) : WeightedAxes := (interpolating_axes c).choose

theorem interpolation (c : Constants) : Interpolates (axesAt c) c :=
  (interpolating_axes c).choose_spec

/-- One free equal-time matrix test also suffices for all the prescribed cuts. -/
theorem tableSupply : TableSupply :=
  fun c => ⟨axesAt c,(free_matrices c).choose,interpolation c,
    fun j _ {_} => free_simulates c (axesAt c) j⟩

/-- The choices fix the site maps before the derivative floor. -/
def freePlan (c : Constants) (m : ℕ → ℕ) : FreePlan c (axesAt c) m :=
  ⟨Boson.runs c,_,freeSelection c,calibratedSeries (freeSelection c) m⟩

def MapLaws.cutPlan (h : MapLaws (elementaryBoundary c) M) (m : ℕ → ℕ) :
    CutPlan h (axesAt c) m :=
  ⟨(prescribedActions h.onCut).runs,_,cutSelection h,calibratedSeries (cutSelection h) m⟩

theorem freeAgreement (c : Constants) (m : ℕ → ℕ) :
    let p := freePlan c m
    let x := p.inputs.witness
    p.approximation = freeApproximation c m ∧
    x.Q.cutoff = (freeApproximation c m).operators.regulator ∧
    x.Q.embed = (freeSelection c).here ∧
    CutoffLimits p.blocks x.C x.Q.embed :=
  ⟨rfl,rfl,rfl,(freeLimits c m).2.2⟩

theorem MapLaws.cutAgreement (h : MapLaws (elementaryBoundary c) M)
    (m : ℕ → ℕ) (o : OperatingData completedHilbert) :
    let p := h.cutPlan m
    let x := h.install p o
    p.approximation = cutApproximation h m ∧
    moveApproximation (h.cutIntertwines (Boson.cutPowerCore c)) p.approximation =
      prescribedApproximation h m ∧
    x.Q.cutoff = (prescribedApproximation h m).operators.regulator ∧
    x.Q.embed = (fun a => ((cutSelection h).here a).trans M.field) ∧
    CutoffLimits p.blocks (h.onCut.continuum (Boson.cutPowerCore c)) p.selection.here ∧
    CutoffLimits p.blocks x.C x.Q.embed := by
  obtain ⟨_,_,_,_,_,_,hc,hx⟩ := Cutoffs.prescribedLimits h m
  exact ⟨rfl,rfl,rfl,rfl,hc,hx⟩

def elementaryInputs (c : Constants) : ElementaryInputs c :=
  (freePlan c id).inputs

theorem elementarySuppliers : ∀ c, Nonempty (ElementaryInputs c) :=
  fun c => ⟨elementaryInputs c⟩

theorem elementary : QG.ScalarModel.Elementary :=
  elementaryOfSuppliers elementarySuppliers

theorem paddedSupply : Construction.PaddedSupply := by
  intro c
  let p := freePlan c id
  exact ⟨axesAt c,p.blocks.series,p.blocks.degrees,(p.selection.bands.permanent c).ref,
    p.blocks.paddedData,p.selection.here,⟨p.selection.stages (C := Boson.continuum c) p.blocks⟩⟩

theorem finiteSupply : FiniteSupply :=
  finiteOfBlocks fun c => ⟨(freePlan c id).blocks.chosen,(freePlan c id).compared.1⟩

end QG.Witness
