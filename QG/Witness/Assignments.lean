import QG.Witness.SharedTables
import QG.Witness.SelectedWitness

/-! One equal-time comparison suffices for any prescribed maps
with the two graph estimates. The time-dependent compressions,
series and placements are chosen after the target dynamics. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction QG.Approximation Boson

variable {c : Constants} {P : WeightedAxes} {L : LabelLists}

structure Plans (c : Constants) (P : WeightedAxes) : Prop where
  free : ∀ m, Nonempty (FreePlan c P m)
  cut : ∀ {M : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) M) m,
    Nonempty (CutPlan h P m)

theorem EqualTime.plans (e : EqualTime c P L) (hp : Interpolates P c) : Plans c P :=
  ⟨matchedPlan hp (Boson.runs c) e.free,
    fun h => matchedPlan hp (prescribedActions h.onCut).runs (e.prescribed h)⟩

theorem Plans.blocks (p : Plans c P) (m : ℕ → ℕ) :
    ∃ b : ChosenBlocks c, b.axes = P ∧ b.Matches (Boson.continuum c) (Boson.values c) := by
  obtain ⟨q⟩ := p.free m
  exact ⟨q.blocks.chosen,rfl,q.compared.1⟩

theorem Plans.assignments (p : Plans c P) (m k : ℕ → ℕ)
    {M : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) M) :
    ∃ (q : FreePlan c P m) (r : CutPlan h P k),
      let x₀ := q.inputs.witness
      ElementaryPoint x₀ ∧ AllComparisons x₀ ∧ globals x₀ ∧ PrefixStable x₀ ∧
      (∀ a v, x₀.Q.embed a v = q.selection.here a v) ∧
      ∀ (o : OperatingData completedHilbert) (f : Factors (h.install r o)),
        M.spectral = f.particle.symm.trans f.radial → M.field = f.finalMap →
        let x := h.install r o
        (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ AllComparisons x ∧
        (∀ a v, x.Q.embed a v = M.field (r.selection.here a v)) ∧
        ∀ a, SiteLimits x₀.Q.cutoff a ∧ SiteLimits x.Q.cutoff a ∧
          q.blocks.chosen.Bottom a none ∧ r.blocks.chosen.Bottom a none := by
  obtain ⟨q⟩ := p.free m
  obtain ⟨r⟩ := p.cut h k
  obtain ⟨hq,hq',hg,hs,_,hu,hb,_⟩ := selectedFree q
  refine ⟨q,r,hq,hq',hg,hs,hu,fun o f he hj => ?_⟩
  obtain ⟨hf,hr,_,hv,hb',_⟩ := h.selectedCut r o f he hj
  exact ⟨hf,hr,hv,fun a => ⟨hq'.2.2.2.2.1 a,hr.2.2.2.2.1 a,hb a,hb' a⟩⟩

def TableSupply : Prop := ∀ c, ∃ P L, Interpolates P c ∧ EqualTime c P L

namespace TableSupply
variable (e : TableSupply)
include e

theorem plans (c : Constants) : ∃ P, Plans c P := by
  obtain ⟨P,_,hp,ht⟩ := e c
  exact ⟨P,ht.plans hp⟩

theorem blocks (c : Constants) :
    ∃ b : ChosenBlocks c, b.Matches (Boson.continuum c) (Boson.values c) := by
  obtain ⟨_,p⟩ := e.plans c
  obtain ⟨b,_,hb⟩ := p.blocks (fun _ => 0)
  exact ⟨b,hb⟩

theorem suppliers : ∀ c, Nonempty (ElementaryInputs c) := by
  intro c
  obtain ⟨_,p⟩ := e.plans c
  obtain ⟨q⟩ := p.free (fun _ => 0)
  exact ⟨q.inputs⟩

theorem elementary : Elementary :=
  elementaryOfSuppliers e.suppliers

end TableSupply
end QG.Witness
