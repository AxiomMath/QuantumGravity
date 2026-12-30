import QG.Witness.BorelFit
import QG.Witness.SelectedWitness

/-! Install the Borel choice on the original oscillator family.
Each assignment uses a choice made against its own continuum. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel Construction Cutoffs QG.Approximation Boson

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Values C.H}
    {m : ℕ → ℕ} {M : Identification completedHilbert}

namespace MatchedPlan
variable (p : MatchedPlan c P C Z m)

def registered : BorelFit p.blocks C Z :=
  (borelFit p.blocks p.runs (U := p.selection.placement p.blocks)
    (p.selection.stages p.blocks).uniform).some

def registeredApproximation : Construction.Approximation c C :=
  placedApproximation p.blocks.data p.runs p.registered.limit

def registeredInputs (q : FreePlan c P m) : ElementaryInputs c :=
  (elementaryBoundary c).withFit q.registeredApproximation

end MatchedPlan

theorem registeredFree (q : FreePlan c P m) :
    let x := q.registeredInputs.witness
    ElementaryPoint x ∧ AllComparisons x ∧ globals x ∧
    x.Q.cutoff = q.blocks.data.regulator ∧
    Nonempty (BorelPlacement (H := completedHilbert) x.Q.embed) := by
  let x := q.registeredInputs.witness
  have h := q.registeredInputs.realizes
  exact ⟨h.1,q.comparisons (x := x) rfl h.2,alwaysInstalled (x := x) h.1.2.2.2.1,
    rfl,⟨q.registered.registration⟩⟩

namespace MapLaws
variable (h : MapLaws (elementaryBoundary c) M) (p : CutPlan h P m)
    (o : OperatingData completedHilbert)

def registeredCut : Realized c :=
  h.realized (Boson.cutPowerCore c) p.registeredApproximation o

theorem registeredAssignment (f : Factors (h.registeredCut p o))
    (he : M.spectral = f.particle.symm.trans f.radial) (hj : M.field = f.finalMap) :
    let x := h.registeredCut p o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ AllComparisons x ∧
    x.Q.cutoff = p.blocks.data.regulator ∧
    (∀ a v, x.Q.embed a v = M.field (p.registered.place a v)) ∧
    Nonempty (BorelPlacement (H := completedHilbert) x.Q.embed) := by
  let x := h.registeredCut p o
  have fit := h.fitted (Boson.cutPowerCore c) p.registeredApproximation o
  have ha := h.assigned (Boson.cutPowerCore c) p.registeredApproximation o f he hj
  exact ⟨(fixedFactors x f).mpr ⟨fit,ha⟩,p.comparisons (x := x) rfl fit,rfl,
    fun _ _ => rfl,⟨p.registered.registration.post M.field⟩⟩

end MapLaws
end QG.Witness
