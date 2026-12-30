import QG.Scalar.Integration.Splitting.RegisteredGroupFreeInput
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts
import QG.Scalar.Scattering.Products.FieldExcessFamilies

/-! Actions on positive adjoint spin packets determine the cut group action. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private groupInput_spin_reconstruct from QG.Scalar.Integration.Splitting.RegisteredGroupFreeInput
open private fieldTrialScalarInput from QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts
open private fieldSpinCoord_phase from QG.Scalar.Scattering.Products.FieldExcessFamilies

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A spin-packet action on at least two positive blocks determines the action after the input cutoff. -/
theorem group_input_action (c : Constants) (out : Bool) (T : Op completedHilbert)
    (h : ∀ {k g : ℕ} {π : SignedPhasePartition k}, FieldBlocks g π → 2 ≤ g →
      ∀ (i : Spins k) (u : SpinWave k),
        (fun t => T ((spinCoord completedSectors k i).adjoint
          (fieldPacketPhase volume c measurable_id π t u))) ∈ fieldClose out (groupFamilies (base c))) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (T * ColourSeries.groupInput c) := by
  classical
  have hField : FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) T := by
    apply FieldAction.families
    intro k e v
    let P : Submodule ℂ (ℝ → completedHilbert.E) := groupFamilies (base c)
    let u : ℝ → completedHilbert.E := e.family (base c) v
    change (fun t => T (u t)) ∈ fieldClose out P
    have hSpin (i : Spins k) :
        ∃ a : SignedPhasePartition k → SpinWave k,
          (∀ π, ¬ FieldMany π → a π = 0) ∧ ∀ t, spinCoord completedSectors k i (u t) =
            ∑ π, fieldPacketPhase volume c measurable_id π t (a π) :=
      fieldTrialScalarInput (base c) measurable_id (spinCoord completedSectors k i)
        (fun hm he t w => fieldSpinCoord_phase (base c) completedSectors rfl i hm he t w) e v
    choose a ha he using hSpin
    rw [show (fun t => T (u t)) =
        ∑ i, ∑ π, fun t => T ((spinCoord completedSectors k i).adjoint
          (fieldPacketPhase volume c measurable_id π t (a i π))) from by
      funext t
      simp only [Finset.sum_apply]
      conv_lhs =>
        rw [groupInput_spin_reconstruct (u t) (fun _ hm => e.other (base c) v t hm), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i t, map_sum, map_sum]]
    apply (fieldClose out P).sum_mem
    intro i _
    apply (fieldClose out P).sum_mem
    intro π _
    by_cases hp : FieldMany π
    · obtain ⟨_, hb, hg, _⟩ := hp
      exact h hb hg i (a i π)
    · simp only [ha i π hp, map_zero]
      exact (fieldClose out P).zero_mem
  have hCut : FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (ColourSeries.groupInput c) := by
    unfold ColourSeries.groupInput
    exact (FieldAction.one out _).sub (by
      simpa only [Nat.cast_ofNat] using fieldFamilies_number (base c) 4 out)
  exact groupFamilies_action (hField.comp hCut) (group_free_input_action c out T h)

end QG.Scalar.Integration.RegisteredSplitting
