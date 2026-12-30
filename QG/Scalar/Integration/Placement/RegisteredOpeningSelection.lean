import QG.Scalar.Integration.Placement.RegisteredOpeningShifts
import QG.Scalar.Integration.Placement.RegisteredOpeningBodies
import QG.Scalar.Integration.Placement.RegisteredPromptClock

/-! One physical floor for both fits, the hard-leg exclusion,
the assigned openings, their copy banks and the prompt shutter. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson Canonical
open Records (releasePromptFloor)
open QG.Scalar.Microscopic.PhysicalLargeBodyOpening (Stored)
open Canonical.BH.IdleLaw (Live Opening Bodies)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- The universal opening conclusions are available *before* choosing
the remaining maps or either plan. Each registered pair itself supplies
the assignment needed to construct the physical body axes. -/
theorem exists_registeredOpening {J : ℝ} {barrier : Barrier}
    (c : Constants) (a : Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (menu : ℕ → Finset Wave) (E : Canonical.Aperture.Family barrier)
    {C τ : ℝ} (hC : 22 ≤ C) (hτ : τ ∈ Ioc 0 (1/2048)) :
    ∃ D : RegisteredClockStarts a A (fun S => (extra S).withPrompt menu),
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        releasePromptFloor E ≤ N ∧ RegisteredFixedExclusion c N ∧
        Nonempty (RegisteredFractionInstallation a (D.schedule N)) ∧
        RegisteredOpeningSeparation C N ∧
        Nonempty (QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ) ∧
        ∀ {x : Realized c} {w : Field x} {f : Factors x}
          (Y : Canonical.BH.System w f J barrier),
          Y.clock.s = D.schedule N → Assigned x f → ∀ (s : Live Y) (U : Opening Y s.val),
            Stored U QG.Scalar.Binding.radiusCalibration τ C → 0 < spacing s.val ∧
              ∃ V : Bodies QG.Scalar.Binding.radiusCalibration U, V.C = C ∧ V.τ = τ := by
  obtain ⟨D, hD⟩ := exists_registeredPromptClock c a A extra menu E
    (C := C) (by linarith) hτ.2
  refine ⟨D, ?_⟩
  filter_upwards [hD, eventually_registeredOpeningSeparation C,
    eventually_registeredOpeningBodies hC hτ] with N hN hsep hb
  refine ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hsep, hN.2.2.2.2, ?_⟩
  intro x w f Y hs
  exact hb c x w f J barrier Y (by rw [hs, (D.timing N).1])

end QG.Scalar.Integration
