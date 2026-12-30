import QG.Witness.BorelInstallation
import QG.Witness.Installed
import QG.Canonical.FactorBounds

/-! The final and stopped cuts are registered separately on the same axes.
Both laws come from the same eight maps on the completed space. -/

noncomputable section
namespace QG.Scalar.Integration
open ScalarModel Construction Witness Boson QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))

/-- The late maps act trivially on the original sectors of order at most two. -/
def LowSectorIdentities : Prop :=
  ∀ U ∈ [F.binding.map, F.clockRotation.map, F.occupied.map, F.emission.map],
    ∀ v, U ((elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v) =
      (elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v

/-- Both derivative floors are arbitrary on the original interpolating axes. -/
def registeredPlans (m k : ℕ → ℕ) :
    CutPlan F.finalLaws (axesAt c) m × CutPlan F.stopLaws (axesAt c) k :=
  (F.finalLaws.cutPlan m, F.stopLaws.cutPlan k)

variable (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)

abbrev finalCut := F.finalLaws.registeredCut p o
abbrev stoppedCut := F.stopLaws.registeredCut q s

def registeredFactors : Factors (finalCut F p o) :=
  F.factorsAt (cutPowerCore c) o p.registeredApproximation

def finalRegistration : BorelPlacement (H := completedHilbert) (finalCut F p o).Q.embed :=
  p.registered.registration.post F.maps.field

def stoppedRegistration : BorelPlacement (H := completedHilbert) (stoppedCut F q s).Q.embed :=
  q.registered.registration.post F.stopMaps.field

theorem registeredSupports (h : LowSectorIdentities F) :
    Canonical.NewSupports (registeredFactors F p o) := h

def RegisteredPair : Prop :=
  let x := finalCut F p o
  let y := stoppedCut F q s
  let f := registeredFactors F p o
  (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧
    Canonical.FactorBounds f ∧
    StoppedComparison x y f (LinearIsometryEquiv.refl ℂ _) ∧ IdentityInjections y ∧
    InstalledLimits x ∧ InstalledLimits y ∧
    x.Q.cutoff = p.blocks.data.regulator ∧ y.Q.cutoff = q.blocks.data.regulator ∧
    (∀ a v, x.Q.embed a v = f.finalMap (p.registered.place a v)) ∧
    (∀ a v, y.Q.embed a v = f.stopped (q.registered.place a v)) ∧
    (∀ t v, y.wait t v = x.wait t v) ∧ (∀ v, y.J.symm v = f.stopped.symm v) ∧
    ∀ v, f.finalMap.symm (f.stopped v) = F.relative.map v

set_option maxHeartbeats 800000 in
theorem registerPair : RegisteredPair F p q o s := by
  unfold RegisteredPair
  let y := stoppedCut F q s
  let f := registeredFactors F p o
  obtain ⟨ha, hl, he, hu, _⟩ := F.finalLaws.registeredAssignment p o f rfl rfl
  obtain ⟨hs, hw, hj, hi, _⟩ := F.finalLaws.stopped (cutPowerCore c) p.registeredApproximation o f
    F.stopLaws q.registeredApproximation s
  have ht := q.comparisons (x := y) rfl hs.2.2.2
  exact ⟨ha, F.controlsAt _ _ _, hs, hi, p.installedLimits he hl, q.installedLimits rfl ht,
    he, rfl, hu, fun _ _ => rfl, hw, hj,
    fun v => f.finalMap.symm_apply_eq.mpr (F.relativeAction v).symm⟩

end QG.Scalar.Integration
