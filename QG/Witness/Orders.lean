import QG.Witness.Stages

/-! Volume V · Assignment. The eight factors are fixed on the original space before either
fit. Their individual two-sided bounds suffice in both orders, with composition of the
losses in input power. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction

variable {H : Hilbert} {U V : Unitary H H} {A : Spectrum H}

/-- First U, then V. Choose the input order for V before that for U. -/
theorem composeControl (hu : GraphControl A U) (hv : GraphControl A V) :
    GraphControl A (U.trans V) := by
  intro p hp
  obtain ⟨q,C,hq,hC,hv'⟩ := hv p hp
  obtain ⟨r,D,hr,hD,hu'⟩ := hu q hq
  refine ⟨r,C*D,hr,mul_pos hC hD,fun v => ?_⟩
  obtain ⟨y,hy,h₁⟩ := hu' v
  obtain ⟨z,hz,h₂⟩ := hv' ⟨U v,hy.choose⟩
  rw [Recognition.graphValue hy _] at h₂
  exact ⟨z,hz,h₂.trans ((mul_le_mul_of_nonneg_left h₁ hC.le).trans_eq (mul_assoc _ _ _).symm)⟩

variable {c : Constants} {b : ElementaryBoundary c}

structure FactorMap (b : ElementaryBoundary c) where
  map : Unitary b.H b.H
  symmetry : b.boundary.symmetry.equivariant map
  forward : GraphControl b.boundary.fock.energy map
  backward : GraphControl b.boundary.fock.energy map.symm

namespace FactorMap
variable (J S : FactorMap b)

def inverse : FactorMap b where
  map := J.map.symm
  symmetry := by
    obtain ⟨ho,hs,hm,ht,hr⟩ := J.symmetry
    have inv (g : b.H.E → b.H.E) (h : ∀ v, J.map (g v) = g (J.map v)) (v : b.H.E) :
        J.map.symm (g v) = g (J.map.symm v) := by
      apply J.map.injective
      rw [J.map.apply_symm_apply,h,J.map.apply_symm_apply]
    exact ⟨J.map.symm_apply_eq.mpr ho.symm,inv _ hs,inv _ hm,fun x => inv _ (ht x),
      fun A hA => inv _ (hr A hA)⟩
  forward := J.backward
  backward := J.forward

theorem laws : MapLaws b ⟨J.map,S.map⟩ :=
  ⟨J.symmetry,S.symmetry,composeControl J.forward S.forward,
    composeControl S.backward J.backward⟩

def trans : FactorMap b where
  map := J.map.trans S.map
  symmetry := (J.laws S).onCut.spectral
  forward := (J.laws S).forward
  backward := (J.laws S).backward

end FactorMap

/-- Bounds and symmetries on all eight maps, including the complementary subspaces. -/
structure FactorFamily (b : ElementaryBoundary c) where
  particle : FactorMap b
  radial : FactorMap b
  regular : FactorMap b
  placement : FactorMap b
  binding : FactorMap b
  clockRotation : FactorMap b
  occupied : FactorMap b
  emission : FactorMap b

namespace FactorFamily
variable (F : FactorFamily b)

def spectral := F.particle.inverse.trans F.radial
def finalMap := (((((F.emission.trans F.occupied).trans F.clockRotation.inverse).trans
  F.binding).trans F.placement).trans F.regular).trans F.particle
def stopped := (((F.occupied.trans F.binding).trans F.placement).trans F.regular).trans F.particle

def maps : Identification b.H := ⟨F.finalMap.map,F.spectral.map⟩
def stopMaps : Identification b.H := ⟨F.stopped.map,F.spectral.map⟩

theorem finalLaws : MapLaws b F.maps := F.finalMap.laws F.spectral
theorem stopLaws : MapLaws b F.stopMaps := F.stopped.laws F.spectral

/-- The relative change from stopped to final cut coordinates uses
the forward clock rotation. -/
def relative := ((F.occupied.trans F.clockRotation).trans F.occupied.inverse).trans F.emission.inverse

theorem relativeAction (v : b.H.E) : F.finalMap.map (F.relative.map v) = F.stopped.map v := by
  change F.particle.map (F.regular.map (F.placement.map (F.binding.map (F.clockRotation.map.symm
    (F.occupied.map (F.emission.map (F.emission.map.symm (F.occupied.map.symm
      (F.clockRotation.map (F.occupied.map v)))))))))) = _
  rw [F.emission.map.apply_symm_apply,F.occupied.map.apply_symm_apply,
    F.clockRotation.map.symm_apply_apply]
  rfl

theorem relativeGraph (T : PartialOp b.H) (v w : b.H.E) :
    Graph T (F.stopped.map v) (F.stopped.map w) ↔
      Graph T (F.finalMap.map (F.relative.map v)) (F.finalMap.map (F.relative.map w)) := by
  rw [F.relativeAction,F.relativeAction]

theorem symmetries (U : Unitary b.H b.H)
    (hU : U ∈ [F.particle.map,F.radial.map,F.regular.map,F.placement.map,F.binding.map,
      F.clockRotation.map,F.occupied.map,F.emission.map]) :
    b.boundary.symmetry.equivariant U := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact F.particle.symmetry
  · exact F.radial.symmetry
  · exact F.regular.symmetry
  · exact F.placement.symmetry
  · exact F.binding.symmetry
  · exact F.clockRotation.symmetry
  · exact F.occupied.symmetry
  · exact F.emission.symmetry

variable (h : CutPowerCore b) (I : StageFit c (F.finalLaws.onCut.continuum h))
    (o : OperatingData b.H)

/-- Construct the dependent record with exactly the preselected maps. Only the comparison
and placement enter after selection. -/
def factors : Factors (F.finalLaws.realized h I.approximation o) where
  particle := F.particle.map
  radial := F.radial.map
  regular := F.regular.map
  placement := F.placement.map
  binding := F.binding.map
  clockRotation := F.clockRotation.map
  occupied := F.occupied.map
  emission := F.emission.map
  symmetries := F.symmetries

theorem selected :
    let x := F.finalLaws.realized h I.approximation o
    let f := F.factors h I o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧ MixedCounts x ∧
    (∀ a, SiteLimits x.Q.cutoff a) ∧ (∀ a v, x.Q.embed a v = f.finalMap (I.place a v)) ∧
    ∀ v, f.finalMap.symm (f.stopped v) = F.relative.map v := by
  have hx := F.finalLaws.principal h I.approximation o (F.factors h I o) rfl rfl
  exact ⟨hx.1,hx.2.1,F.finalLaws.prescribedMixed h I o,I.siteLimits,
    fun _ _ => rfl,fun v => F.finalMap.map.symm_apply_eq.mpr (F.relativeAction v).symm⟩

theorem stoppedComparison (S : StageFit c (F.stopLaws.onCut.continuum h))
    (o' : OperatingData b.H) :
    let x := F.finalLaws.realized h I.approximation o
    let y := F.stopLaws.realized h S.approximation o'
    let f := F.factors h I o
    StoppedComparison x y f (LinearIsometryEquiv.refl ℂ _) ∧
    IdentityInjections y ∧ BothTests y ∧ MixedCounts y ∧ afterAssignment x f ∧
    (∀ a, SiteLimits y.Q.cutoff a) ∧
    ∀ (q : ℝ → ℂ), Measurable q → ∀ v w, Graph (y.D.energy.mult q) (y.J v) (y.J w) ↔
      Graph (x.D.energy.mult q) (x.J (F.relative.map v)) (x.J (F.relative.map w)) := by
  have hs := F.finalLaws.stopped h I.approximation o (F.factors h I o)
    F.stopLaws S.approximation o'
  exact ⟨hs.1,hs.2.2.2.1,hs.2.2.2.2.1,F.stopLaws.prescribedMixed h S o',
    hs.2.2.2.2.2,S.siteLimits,fun q _ => F.relativeGraph ((MapLaws.energy F.maps).mult q)⟩

end FactorFamily
end QG.Witness
