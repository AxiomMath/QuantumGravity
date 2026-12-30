import QG.Witness.PaddedAssignment

/-! Preserve a supplied placement through both applications. The
static criteria also work when no placement has yet been chosen. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction Cutoffs Boson

variable {c : Constants} {m : Identification completedHilbert}

namespace PaddedPlan
variable (p : PaddedPlan c)

def Matches (C : Continuum c.hbar) (Z : Values C.H) : Prop :=
  ∃ U : Placement p.regulator C, Nonempty (StageTests p.regulator C U p.visits.values Z)

variable {U : Placement p.regulator (Boson.continuum c)}
  (T : StageTests p.regulator (Boson.continuum c) U p.visits.values (Boson.values c))

def atStages : ElementaryInputs c :=
  (elementaryBoundary c).withFit (p.data.approximation (Boson.runs c) T)

theorem freeAt :
    let x := (p.atStages T).witness
    ElementaryPoint x ∧ FullFit x.Q.cutoff x.C x.Q.embed ∧ BothTests x ∧ MixedCounts x ∧
    (∀ a, SiteLimits x.Q.cutoff a ∧ p.Bottom a none) ∧
    (∀ a v, x.Q.embed a v = U a v) ∧ p.StaticFit freeMap := by
  have h := (p.atStages T).realizes
  exact ⟨h.1,h.2,testsOfFit h.2,mixedOfFit h.2,fun a => ⟨p.limits a,p.entire a⟩,
    fun _ _ => rfl,p.freeIff.mpr ⟨U,h.2⟩⟩

variable (h : MapLaws (elementaryBoundary c) m)
  {V : Placement p.regulator (h.onCut.continuum (Boson.cutPowerCore c))}
  (S : StageTests p.regulator (h.onCut.continuum (Boson.cutPowerCore c)) V
    p.visits.values (prescribedActions h.onCut).values)
  (o : OperatingData completedHilbert)

def cutAt : Realized c :=
  h.realized (Boson.cutPowerCore c) (p.data.approximation (prescribedActions h.onCut).runs S) o

theorem assignedAt (f : Factors (p.cutAt h S o))
    (he : m.spectral = f.particle.symm.trans f.radial) (hj : m.field = f.finalMap) :
    let x := p.cutAt h S o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧ MixedCounts x ∧
    (∀ a, SiteLimits x.Q.cutoff a ∧ p.Bottom a none) ∧
    (∀ a v, x.Q.embed a v = m.field (V a v)) ∧
    p.StaticFit (m.field.trans m.spectral) := by
  let A := p.data.approximation (prescribedActions h.onCut).runs S
  have ha := h.principal (Boson.cutPowerCore c) A o f he hj
  exact ⟨ha.1,ha.2.1,mixedOfFit ha.1.1.1,fun a => ⟨p.limits a,p.entire a⟩,fun _ _ => rfl,
    (p.cutIff h).mpr ⟨V,A.fit⟩⟩

end PaddedPlan

theorem atPadded (p : PaddedPlan c) (h : p.Matches (Boson.continuum c) (Boson.values c)) :
    ∃ x : Realized c, x.Q.cutoff = p.regulator ∧ ElementaryPoint x ∧
      FullFit x.Q.cutoff x.C x.Q.embed ∧ BothTests x ∧ MixedCounts x ∧
      ∀ a : Site, SiteLimits x.Q.cutoff a ∧ p.Bottom a none := by
  obtain ⟨_,⟨T⟩⟩ := h
  obtain ⟨hp,hf,ht,hm,hl,_⟩ := p.freeAt T
  exact ⟨(p.atStages T).witness,rfl,hp,hf,ht,hm,hl⟩

theorem stageSuppliers (h : ∀ c, ∃ p : PaddedPlan c, p.Matches (Boson.continuum c) (Boson.values c)) :
    ∀ c, Nonempty (ElementaryInputs c) := by
  intro c
  obtain ⟨p,_,⟨T⟩⟩ := h c
  exact ⟨p.atStages T⟩

end QG.Witness
