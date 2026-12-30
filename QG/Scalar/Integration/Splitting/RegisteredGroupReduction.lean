import QG.Scalar.Integration.Splitting.RegisteredGroupInput
import QG.Scalar.Integration.Splitting.RegisteredGroupPackets
import QG.Scalar.Integration.Splitting.RegisteredGroupTest

/-! Check the protected row on independently flying nonvacuum factors
before passing to arbitrary positive partitions and the free component. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The product rule only has to handle tuples inside some finite
energy window. The window can depend on the tuple. -/
theorem group_guarded (c : Constants) (out : Bool) (T : Op completedHilbert)
    (h : ∀ {g : ℕ}, 2 ≤ g → ∀ r : ℕ, ∀ d ≥ (0 : ℝ), ∀ v : Fin g → completedHilbert.E,
      (∀ i, v i ∈ orderedLow completedSectors r) →
      (∀ i, orderedCount completedSectors 0 (v i) = 0) →
      (∀ i, boundedEnergy (base c) d (v i)) →
      (fun t => T (fieldGroup (x := base c) completedSectors r v t)) ∈
        fieldClose out (groupFamilies (base c))) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (T * ColourSeries.groupInput c) := by
  refine group_input_action c out T ?_
  intro k g π hπ hg i u
  have act : FieldAction out (groupProducts c g k) (groupFamilies (base c)) T := by
    apply FieldAction.span
    rintro _ ⟨v, hv, hz, rfl⟩
    exact group_test c out T (h hg k) v hv hz
  exact act.close (groupProducts_packet c out hπ (by omega) i u)

end QG.Scalar.Integration.RegisteredSplitting
