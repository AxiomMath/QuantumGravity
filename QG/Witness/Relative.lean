import QG.Witness.Concrete

/-! At B = Fₑ J use the prescribed site comparison itself to prove
the power-domain assertions. This route to 16(i) takes no elementary
fit. It also gives a direct comparison of the two stage inputs. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction Boson

namespace CutStages
variable {c : Constants} {B : Unitary completedHilbert completedHilbert}

theorem mappedTotal (c : Constants) (B : Unitary completedHilbert completedHilbert) :
    Recognition.Total (B ∘ cutVector c) := by
  have he : ⇑(Finsupp.linearCombination ℂ (B ∘ cutVector c)) =
      B ∘ Finsupp.linearCombination ℂ (cutVector c) := by
    funext f
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Function.comp_apply,map_sum,map_smul]
  rw [Recognition.Total,he]
  exact B.surjective.denseRange.comp (cutTotal c) B.continuous

variable (I : CutStages c B)

include I in
theorem placedPower (z : Label) (p : ℝ) :
    B (cutVector c z) ∈ ((fock c.hbar).energy.power p).domain :=
  (I.columns.move B).firstPower (orbit c) (mappedTotal c B) I.wait z p

variable (hi : GraphControl (fock c.hbar).energy B.symm)

include I hi in
theorem cutPower (p : ℝ) (hp : 0 ≤ p) (z : Label) :
    cutVector c z ∈ ((fock c.hbar).energy.power p).domain := by
  obtain ⟨q,_,_,_,h⟩ := hi p hp
  have he := (h ⟨_,I.placedPower z q⟩).choose_spec.1.choose
  simpa only [B.symm_apply_apply] using he

include I hi in
theorem root (z : Label) : cutVector c z ∈ (fock c.hbar).energy.root.domain := by
  have h := I.cutPower hi 1 zero_le_one z
  rw [Spectral.powerOneDomain] at h
  exact Spectral.operatorToRoot (orbit c).positive h


end CutStages

variable {c : Constants} {m : Identification completedHilbert}

namespace MapLaws

variable (h : MapLaws (elementaryBoundary c) m)
    (I : CutStages c (m.field.trans m.spectral))
    (o : OperatingData completedHilbert)

/-- Use only the prescribed cut comparison, independently of any
elementary approximation or other assignments. -/
def stages : StageFit c (h.onCut.continuum (Boson.cutPowerCore c)) :=
  StageColumns.attach _ I.columns ((h.cutCalibration (Boson.cutPowerCore c) _).mpr I.wait)

theorem stageValues : I.columns.values = (prescribedActions h.onCut).values :=
  runsUnique (h.stages I).runs (prescribedActions h.onCut).runs

def stagesOfTests {p : Plan c} (D : Cutoffs.FiniteData p)
    (U : Placement D.regulator (h.onCut.continuum (Boson.cutPowerCore c)))
    (T : Cutoffs.StageTests D.regulator (h.onCut.continuum (Boson.cutPowerCore c))
      U D.visits.values (prescribedActions h.onCut).values) :
    CutStages c (m.field.trans m.spectral) :=
  ⟨columnsOfTests D U T, (h.cutCalibration (Boson.cutPowerCore c) _).mp (prescribedActions h.onCut).runs.calibrated⟩

def witness := h.realized (Boson.cutPowerCore c) (h.stages I).approximation o

theorem result (f : Factors (h.witness I o)) (he : m.spectral = f.particle.symm.trans f.radial)
    (hj : m.field = f.finalMap) :
    let x := h.witness I o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧ MixedCounts x ∧
    (∀ a, SiteLimits x.Q.cutoff a) ∧ ∀ a v, x.Q.embed a v = m.field (I.columns.place a v) := by
  have hr := h.principal (Boson.cutPowerCore c) (h.stages I).approximation o f he hj
  exact ⟨hr.1,hr.2.1,h.prescribedMixed _ (h.stages I) o,
    (h.stages I).siteLimits,fun _ _ => rfl⟩

end MapLaws

/-- The two actual cut placements at the same constants. In particular
no comparison, availability or field identification for x₀ is used to
supply any of these data for x. -/
theorem bothPlacements (I₀ : FreeStages c) (h : MapLaws (elementaryBoundary c) m)
    (I : CutStages c (m.field.trans m.spectral)) (o : OperatingData completedHilbert)
    (f : Factors (h.witness I o)) (he : m.spectral = f.particle.symm.trans f.radial)
    (hj : m.field = f.finalMap) :
    let x₀ := I₀.inputs.witness
    let x := h.witness I o
    (ElementaryPoint x₀ ∧ FullFit x₀.Q.cutoff x₀.C x₀.Q.embed ∧ BothTests x₀ ∧ MixedCounts x₀) ∧
    ((ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧ MixedCounts x) ∧
    (∀ a, SiteLimits x₀.Q.cutoff a ∧ SiteLimits x.Q.cutoff a) ∧
    (∀ a v, x₀.Q.embed a v = I₀.columns.place a v) ∧
    (∀ a v, x.Q.embed a v = m.field (I.columns.place a v)) ∧
    I₀.columns.values = Boson.values c ∧ I.columns.values = (prescribedActions h.onCut).values := by
  obtain ⟨h₀,h₁,hs,hu,hv,_⟩ := twoAssignments I₀.stages h o (h.stages I) f he hj
  exact ⟨h₀,h₁,hs,hu,hv,I₀.values,h.stageValues I⟩

end QG.Witness
