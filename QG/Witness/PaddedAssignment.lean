import QG.Witness.RadialFit
import QG.Witness.Orders

/-! Both applications of the all-site condition on the direct radial construction. Keep the
two count comparisons on their actual targets. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction Boson

variable {c : Constants} {m : Identification completedHilbert}

def StaticSupply : Prop :=
  ∀ c, ∃ p : PaddedPlan c, p.StaticFit freeMap

/-- Install the eight given factors with an arbitrary approximation,
including one supplied directly by the radial construction. -/
def FactorFamily.factorsAt {b : ElementaryBoundary c} (F : FactorFamily b)
    (hc : CutPowerCore b) (o : OperatingData b.H)
    (a : Construction.Approximation c (F.finalLaws.onCut.continuum hc)) :
    Factors (F.finalLaws.realized hc a o) :=
  ⟨F.particle.map,F.radial.map,F.regular.map,F.placement.map,F.binding.map,
    F.clockRotation.map,F.occupied.map,F.emission.map,F.symmetries⟩

theorem FactorFamily.controlsAt {b : ElementaryBoundary c} (F : FactorFamily b)
    (hc : CutPowerCore b) (o : OperatingData b.H)
    (a : Construction.Approximation c (F.finalLaws.onCut.continuum hc)) :
    let x := F.finalLaws.realized hc a o
    let f := F.factorsAt hc o a
    ∀ U ∈ [f.particle,f.radial,f.regular,f.placement,f.binding,f.clockRotation,
      f.occupied,f.emission], GraphControl x.F.energy U ∧ GraphControl x.F.energy U.symm := by
  intro x f U hU
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨F.particle.forward,F.particle.backward⟩
  · exact ⟨F.radial.forward,F.radial.backward⟩
  · exact ⟨F.regular.forward,F.regular.backward⟩
  · exact ⟨F.placement.forward,F.placement.backward⟩
  · exact ⟨F.binding.forward,F.binding.backward⟩
  · exact ⟨F.clockRotation.forward,F.clockRotation.backward⟩
  · exact ⟨F.occupied.forward,F.occupied.backward⟩
  · exact ⟨F.emission.forward,F.emission.backward⟩

namespace PaddedPlan
variable (p : PaddedPlan c)

def inputs (a : p.StaticFit freeMap) : ElementaryInputs c :=
  (elementaryBoundary c).withFit (p.freeFit a)

variable (h : MapLaws (elementaryBoundary c) m)
    (a : p.StaticFit (m.field.trans m.spectral)) (o : OperatingData completedHilbert)

def prescribed : Realized c :=
  h.realized (Boson.cutPowerCore c) (p.cutFit h a) o

theorem assigned (f : Factors (p.prescribed h a o)) (he : m.spectral = f.particle.symm.trans f.radial)
    (hj : m.field = f.finalMap) :
    let x := p.prescribed h a o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧ MixedCounts x ∧
    (∀ i, SiteLimits x.Q.cutoff i) ∧
    ∀ i v, x.Q.embed i v = m.field ((p.cutFit h a).place i v) := by
  have ha := h.principal (Boson.cutPowerCore c) (p.cutFit h a) o f he hj
  exact ⟨ha.1,ha.2.1,mixedOfFit ha.1.1.1,p.limits,fun _ _ => rfl⟩

theorem orders (F : FactorFamily (elementaryBoundary c))
    (af : p.StaticFit (F.finalMap.map.trans F.spectral.map))
    (ps : PaddedPlan c)
    (as : ps.StaticFit (F.stopped.map.trans F.spectral.map))
    (os : OperatingData completedHilbert) :
    let x := p.prescribed F.finalLaws af o
    let f := F.factorsAt (Boson.cutPowerCore c) o (p.cutFit F.finalLaws af)
    let y := ps.prescribed F.stopLaws as os
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧
    StoppedComparison x y f (LinearIsometryEquiv.refl ℂ _) ∧ afterAssignment x f ∧
    (BothTests x ∧ BothTests y) ∧ (MixedCounts x ∧ MixedCounts y) ∧
    (∀ i, SiteLimits x.Q.cutoff i ∧ SiteLimits y.Q.cutoff i) ∧
    (∀ i v, x.Q.embed i v = f.finalMap ((p.cutFit F.finalLaws af).place i v)) ∧
    (∀ i v, y.Q.embed i v = f.stopped ((ps.cutFit F.stopLaws as).place i v)) ∧
    (∀ v, f.finalMap.symm (f.stopped v) = F.relative.map v) ∧
    ∀ t v, x.wait t v = y.wait t v := by
  let hc := Boson.cutPowerCore c
  let r := p.cutFit F.finalLaws af
  let s := ps.cutFit F.stopLaws as
  let f := F.factorsAt hc o r
  obtain ⟨ha,ht,hm,hl,hu⟩ := p.assigned F.finalLaws af o f rfl rfl
  have hy := F.finalLaws.stopped hc r o f F.stopLaws s os
  exact ⟨ha,hy.1,hy.2.2.2.2.2,⟨ht,hy.2.2.2.2.1⟩,
    ⟨hm,mixedOfFit (F.stopLaws.fitted hc s os)⟩,
    fun i => ⟨hl i,ps.limits i⟩,hu,fun _ _ => rfl,
    fun v => F.finalMap.map.symm_apply_eq.mpr (F.relativeAction v).symm,fun _ _ => rfl⟩

end PaddedPlan

theorem paddedSuppliers (supply : StaticSupply) : ∀ c, Nonempty (ElementaryInputs c) := by
  intro c
  obtain ⟨p,a⟩ := supply c
  exact ⟨p.inputs a⟩

theorem elementaryOfPadded (supply : StaticSupply) : Elementary :=
  elementaryOfSuppliers (paddedSuppliers supply)

theorem bothPadded (p₀ p : PaddedPlan c)
    (a₀ : p₀.StaticFit freeMap)
    (h : MapLaws (elementaryBoundary c) m)
    (a : p.StaticFit (m.field.trans m.spectral)) (o : OperatingData completedHilbert)
    (f : Factors (p.prescribed h a o))
    (he : m.spectral = f.particle.symm.trans f.radial) (hj : m.field = f.finalMap) :
    let i := p₀.inputs a₀
    let x₀ := i.witness
    let x := p.prescribed h a o
    x₀.Q.cutoff.chart = Geometry.einsteinChart c ∧ x.Q.cutoff.chart = Geometry.einsteinChart c ∧
    (ElementaryPoint x₀ ∧ FullFit x₀.Q.cutoff x₀.C x₀.Q.embed ∧ BothTests x₀ ∧ MixedCounts x₀) ∧
    ((ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧ MixedCounts x) ∧
    (∀ i, SiteLimits x₀.Q.cutoff i ∧ SiteLimits x.Q.cutoff i) ∧
    (∀ i v, x₀.Q.embed i v = (p₀.freeFit a₀).place i v) ∧
    (∀ i v, x.Q.embed i v = m.field ((p.cutFit h a).place i v)) ∧
    (∀ out v, Tendsto (fun t => x₀.wait (-t) (x₀.F.free t v)) (times out) (𝓝 (waveMap x₀ out v))) ∧
    ∀ v, (freeWave i true).symm (freeWave i false v) = collision x₀ 1 v ∧ collision x₀ 1 v = v := by
  let i := p₀.inputs a₀
  obtain ⟨ha,ht,hm,hl,hu⟩ := p.assigned h a o f he hj
  obtain ⟨hp,hf,ht₀,_,hw,hc⟩ := elementaryAt i
  exact ⟨rfl,rfl,⟨hp,hf,ht₀,mixedOfFit hf⟩,⟨ha,ht,hm⟩,
    fun s => ⟨p₀.limits s,hl s⟩,fun _ _ => rfl,hu,hw,hc⟩

end QG.Witness
