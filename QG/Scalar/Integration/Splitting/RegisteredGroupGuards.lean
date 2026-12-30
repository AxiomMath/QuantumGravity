import QG.Scalar.Integration.Splitting.RegisteredFieldGuards
import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Integration.LocalTests.RegisteredVisibleFamilies

/-! Group action of the diagonal guards of the registered colours. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem groupAction_of_free_commute {c : Constants} (x : Realized c)
    {out : Bool} {T : Op x.H}
    (h : FieldAction out (fieldFamilies x) (fieldFamilies x) T)
    (hFree : ∀ v t, T (x.F.free t v) = x.F.free t (T v)) :
    FieldAction out (groupFamilies x) (groupFamilies x) T := by
  apply groupFamilies_action
  · intro u hu ε hε
    obtain ⟨v, hv, hNear⟩ := h u hu ε hε
    exact ⟨v, groupFamilies_field x hv, hNear⟩
  · intro v
    rw [show (fun t => T (x.F.free t v)) = (fun t => x.F.free t (T v)) from funext (hFree v)]
    exact fieldClose_base out (groupFamilies_free x (T v))

/-- Energy projections preserve the grouped phases and the free orbit. -/
theorem groupFamilies_energy {c : Constants} (x : Realized c) {A : Set ℝ}
    (hA : MeasurableSet A) (out : Bool) :
    FieldAction out (groupFamilies x) (groupFamilies x) (x.F.energy.P A) :=
  groupAction_of_free_commute x (fieldFamilies_energy x hA out)
    (fun v t => delayFreeCommutation_of_energyProjection x hA t v)

/-- Bounded Borel energy multipliers preserve the group families. -/
theorem energy_bounded_group (c : Constants) {f : ℝ → ℂ} (hf : IsBoundedBorel f) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) ((base c).F.energy.bounded f) := by
  apply groupAction_of_free_commute (base c) (energy_bounded_action c hf out)
  intro v t
  rw [Fock.free, boundedMul (base c).F.energy hf (forwardBB c.hbar t),
    boundedMul (base c).F.energy (forwardBB c.hbar t) hf, mul_comm]

/-- The selected visible carrier preserves the group families. -/
theorem visible_group (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (outerVisibleCarrierProjection completedSectors c visible j stage) :=
  groupAction_of_free_commute (base c) (visible_action c visible j stage out)
    (ColourSeries.visible_project_free c (outerVisibleCarrierObservable c visible j stage)
      (measurableSet_singleton 1))

/-- The outer subtraction projection preserves the group families. -/
theorem subtraction_group (c : Constants) (visible : ℕ) (B price : ℝ) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (outerSubtractionProjection completedSectors c visible B price) :=
  groupAction_of_free_commute (base c) (subtraction_action c visible B price out)
    (ColourSeries.visible_project_free c (outerSubtractionObservable c visible B price)
      (measurableSet_singleton 1))

/-- The middle guard preserves the group families with its original energy band. -/
theorem middle_group (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (RegisteredSubtraction.middle c visible stage j) :=
  (subtraction_group c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) out).mul
    (groupFamilies_energy (base c) (show MeasurableSet (RegisteredSubtraction.band c j) from
      measurableSet_Icc) out)

end QG.Scalar.Integration.RegisteredSplitting
