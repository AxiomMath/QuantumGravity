import QG.Witness.Elementary
import QG.Cutoffs.CountEnergy

/-! For both constructions the placement is fixed. Pass to the degree limit at every fixed
site and to the continuum in the given placement, including the physical postcomposition in
16(i). -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction QG.Approximation Cutoffs Boson

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Values C.H}
    {m : ℕ → ℕ} {M : Identification completedHilbert}

structure InstalledLimits (x : Realized c) : Prop where
  comparisons : AllComparisons x
  degree : DegreeEstimates x.Q.cutoff
  energy : EnergyCounts x.Q.cutoff x.C x.Q.embed

theorem MatchedPlan.installedLimits (p : MatchedPlan c P C Z m) {x : Realized c}
    (eq : x.Q.cutoff = p.blocks.data.regulator) (h : AllComparisons x) : InstalledLimits x := by
  have he (D : Continuum c.hbar) (U : Placement p.blocks.data.regulator D) :
      FullFit p.blocks.data.regulator D U → EnergyCounts p.blocks.data.regulator D U :=
    p.blocks.chosen.direct.data.energyCounts
  rw [← eq] at he
  exact ⟨h,eq.symm ▸ p.blocks.degree,he x.C x.Q.embed h.1⟩

theorem elementaryLimits (c : Constants) :
    let x := (elementaryInputs c).witness
    let p := freePlan c id
    ElementaryPoint x ∧ InstalledLimits x ∧ globals x ∧ PrefixStable x ∧
    x.Q.cutoff = p.blocks.data.regulator ∧
    (∀ a v, x.Q.embed a v = p.selection.here a v) ∧
    ∀ a, p.blocks.chosen.Bottom a none := by
  let p := freePlan c id
  obtain ⟨hp,hl,hg,hs,eq,hu,hb,_⟩ := selectedFree p
  exact ⟨hp,p.installedLimits eq hl,hg,hs,eq,hu,hb⟩

namespace MapLaws
variable (h : MapLaws (elementaryBoundary c) M) (o : OperatingData completedHilbert)

/-- Relative energy and untransported fields at the cut. -/
theorem cutLimits (m : ℕ → ℕ) :
    let p := h.cutPlan m
    let D := h.onCut.continuum (Boson.cutPowerCore c)
    let r := p.blocks.data.regulator
    let U : Placement r D := p.selection.here
    FullFit r D U ∧ EnergyCounts r D U ∧
    (∀ a, SiteLimits r a ∧ p.blocks.chosen.Bottom a none) ∧
    ∀ g s, WaitLimits (levelArray r g s) D (fun i => U (site i.setting)) ∧
      AllLevels r D U g s ∧ Tests (levelArray r g s) D.kernel D.extended := by
  let p := h.cutPlan m
  obtain ⟨_,hf,ha,ht⟩ := p.compared
  exact ⟨hf,p.blocks.chosen.direct.data.energyCounts hf,ha,
    fun g s => ⟨p.selection.displaced_wait (C := h.onCut.continuum (Boson.cutPowerCore c))
      p.blocks p.runs g s,ht g s⟩⟩

def prescribedPoint : Realized c := h.install (h.cutPlan id) o

theorem prescribedLimits :
    let x := h.prescribedPoint o
    let p := h.cutPlan id
    InstalledLimits x ∧ x.J = M.field ∧ x.energyMap = M.spectral ∧
    x.Q.cutoff = p.blocks.data.regulator ∧
    (∀ a v, x.Q.embed a v = M.field (p.selection.here a v)) ∧
    (∀ a, p.blocks.chosen.Bottom a none) ∧
    ∀ r, x.Q.operation r = if o.available r then some r.proposed else none := by
  let p := h.cutPlan id
  have fit := h.fitted (Boson.cutPowerCore c) p.approximation o
  have hc := p.comparisons (x := h.prescribedPoint o) rfl fit
  exact ⟨p.installedLimits rfl hc,rfl,rfl,rfl,fun _ _ => rfl,p.blocks.chosen.entire,fun _ => rfl⟩

/-- Apply the equivalence at exactly these factors on this realization. -/
theorem clauseI (f : Factors (h.prescribedPoint o))
    (he : M.spectral = f.particle.symm.trans f.radial) (hj : M.field = f.finalMap) :
    let x := h.prescribedPoint o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ InstalledLimits x ∧
    (∀ a v, x.Q.embed a v = f.finalMap ((h.cutPlan id).selection.here a v)) ∧
    (∀ (q : Four → ℂ), Measurable q → ∀ v w, Graph (x.C.charge.mult q) v w ↔
      Graph (x.F.charge.mult q) (M.spectral v) (M.spectral w)) ∧
    ∀ (q : ℝ → ℂ), Measurable q → ∀ v w, Graph (x.D.energy.mult q) (x.J v) (x.J w) ↔
      Graph (x.F.energy.mult q) (M.spectral (M.field v)) (M.spectral (M.field w)) := by
  let p := h.cutPlan id
  obtain ⟨ha,hl,eq,hu,_,hg⟩ := h.selectedCut p o f he hj
  exact ⟨ha,p.installedLimits eq hl,fun a v => (hu a v).trans
    (congrArg (fun U => U (p.selection.here a v)) hj),
    (h.physicalLaw (Boson.cutPowerCore c) p.approximation o).2.1,hg⟩

end MapLaws

/-- A single arbitrary site, with its given shapes, in both series.
The same formulas apply when it is outside the first assigned box. -/
theorem bothApplications (h : MapLaws (elementaryBoundary c) M) (o : OperatingData completedHilbert) :
    let x₀ := (elementaryInputs c).witness
    let x := h.prescribedPoint o
    InstalledLimits x₀ ∧ InstalledLimits x ∧
    ∀ a, SiteLimits x₀.Q.cutoff a ∧ SiteLimits x.Q.cutoff a ∧
      (freePlan c id).blocks.chosen.Bottom a none ∧
      (h.cutPlan id).blocks.chosen.Bottom a none := by
  obtain ⟨_,h₀,_,_,_,_,hb⟩ := elementaryLimits c
  obtain ⟨hx,_,_,_,_,hb',_⟩ := h.prescribedLimits o
  exact ⟨h₀,hx,fun a => ⟨h₀.comparisons.2.2.2.2.1 a,hx.comparisons.2.2.2.2.1 a,
    hb a,hb' a⟩⟩

end QG.Witness
