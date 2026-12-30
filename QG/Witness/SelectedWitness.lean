import QG.Witness.MatchedPlan
import QG.Witness.StockTransfer

/-! Both applications on the series and maps selected for the
specified targets. Every conclusion below is at the installed maps. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction QG.Approximation Boson

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {M : Identification completedHilbert}

theorem selectedFree (p : FreePlan c P m) :
    let i := p.inputs
    let x := i.witness
    ElementaryPoint x ∧ AllComparisons x ∧ globals x ∧ PrefixStable x ∧
    x.Q.cutoff = p.blocks.data.regulator ∧
    (∀ a v, x.Q.embed a v = p.selection.here a v) ∧
    (∀ a, p.blocks.chosen.Bottom a none) ∧
    (∀ out, Transported x.F.charge x.C.charge (freeWave i out)) ∧
    (∀ out v w, Graph x.F.energy.operator v w ↔
      Graph x.D.energy.operator (freeWave i out v) (freeWave i out w)) ∧
    (∀ v w, Graph x.K.operator v w ↔ w = 0) ∧
    (∀ out v, Tendsto (fun t => x.wait (-t) (x.Q.comparison out
      (x.θ.comparison.phaseShift out t (x.F.free t v)))) (times out) (𝓝 (waveMap x out v)) ∧
      Tendsto (fun t => x.F.free (-t) ((x.θ.comparison.phaseShift out t).symm
        ((x.Q.comparison out).toContinuousLinearMap.adjoint (x.wait t v))))
        (times out) (𝓝 ((freeWave i out).symm v))) ∧
    ∀ v, (freeWave i true).symm (freeWave i false v) = collision x 1 v ∧ collision x 1 v = v := by
  let i := p.inputs
  have hg := alwaysInstalled (x := i.witness) i.realizes.1.2.2.2.1
  exact ⟨i.realizes.1,p.comparisons (x := i.witness) rfl i.realizes.2,hg,
    stableIffPrefix.mp (fun _ _ _ _ => ⟨fun _ => hg _,fun _ => hg _⟩),rfl,fun _ _ => rfl,
    p.blocks.chosen.entire,freeCharge i,freeEnergyGraph i,freeCollisionGraph i,
    fun out v => ⟨freeWaveLimit i out v,freeInverseLimit i out v⟩,freeScattering i⟩

theorem MapLaws.selectedCut (h : MapLaws (elementaryBoundary c) M) (p : CutPlan h P m)
    (o : OperatingData completedHilbert) (f : Factors (h.install p o))
    (he : M.spectral = f.particle.symm.trans f.radial) (hj : M.field = f.finalMap) :
    let x := h.install p o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ AllComparisons x ∧
    x.Q.cutoff = p.blocks.data.regulator ∧
    (∀ a v, x.Q.embed a v = M.field (p.selection.here a v)) ∧
    (∀ a, p.blocks.chosen.Bottom a none) ∧
    ∀ (q : ℝ → ℂ), Measurable q → ∀ v w, Graph (x.D.energy.mult q) (x.J v) (x.J w) ↔
      Graph (x.F.energy.mult q) (M.spectral (M.field v)) (M.spectral (M.field w)) := by
  let x := h.install p o
  have fit := h.fitted (Boson.cutPowerCore c) p.approximation o
  have ha := h.assigned (Boson.cutPowerCore c) p.approximation o f he hj
  exact ⟨(fixedFactors x f).mpr ⟨fit,ha⟩,p.comparisons (x := x) rfl fit,rfl,fun _ _ => rfl,
    p.blocks.chosen.entire,(h.physicalLaw (Boson.cutPowerCore c) p.approximation o).2.2⟩

theorem FactorFamily.selectedOrders (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (s : CutPlan F.stopLaws P k)
    (o os : OperatingData completedHilbert) :
    let x := F.finalLaws.install p o
    let y := F.stopLaws.install s os
    let f := F.factorsAt (Boson.cutPowerCore c) o p.approximation
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧
    AllComparisons x ∧ AllComparisons y ∧
    StoppedComparison x y f (LinearIsometryEquiv.refl ℂ _) ∧ afterAssignment x f ∧
    (∀ a v, x.Q.embed a v = f.finalMap (p.selection.here a v)) ∧
    (∀ a v, y.Q.embed a v = f.stopped (s.selection.here a v)) ∧
    (∀ t v, y.wait t v = x.wait t v) ∧
    (∀ v, f.finalMap.symm (f.stopped v) = F.relative.map v) ∧
    ∀ (q : ℝ → ℂ), Measurable q → ∀ v w, Graph (y.D.energy.mult q) (y.J v) (y.J w) ↔
      Graph (x.D.energy.mult q) (x.J (F.relative.map v)) (x.J (F.relative.map w)) := by
  let hc := Boson.cutPowerCore c
  let f := F.factorsAt hc o p.approximation
  have hx := F.finalLaws.selectedCut p o f rfl rfl
  have hy := F.finalLaws.stopped hc p.approximation o f F.stopLaws s.approximation os
  have fit := F.stopLaws.fitted hc s.approximation os
  exact ⟨hx.1,hx.2.1,s.comparisons (x := F.stopLaws.install s os) rfl fit,hy.1,hy.2.2.2.2.2,
    hx.2.2.2.1,fun _ _ => rfl,hy.2.1,
    fun v => F.finalMap.map.symm_apply_eq.mpr (F.relativeAction v).symm,
    fun q _ => F.relativeGraph ((MapLaws.energy F.maps).mult q)⟩

end QG.Witness
