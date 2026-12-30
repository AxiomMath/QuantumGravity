import QG.Scalar.Integration.Placement.RegisteredPricedOpening
import QG.Scalar.Integration.Placement.RegisteredFixedCopy
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateModeSelection
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHard

/-! Select the localized moving table and the opening on one common tail. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson Canonical
open Canonical.MovingProduct (Cell)
open Canonical.BindingRanges (scale)
open Records (releasePromptFloor)
open QG.Scalar.Microscopic.PhysicalLargeBodyOpening (Stored)
open Canonical.BH.IdleLaw (Live Opening Bodies)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The supplied fixed-stage menus select one localized schedule.
The opening and tuple estimates use `max 22 S.C` on the same tail
as the marked table, whose reserve retains the original `S.C`. -/
theorem exists_registeredMarkedStarts {J : ℝ} {barrier : Barrier}
    (c : Constants) (a : Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (menu : ℕ → Finset Wave) (E : Canonical.Aperture.Family barrier)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (start accuracy size : ℕ → ℕ)
    (tests : ℕ → Cell → Finset (Op (elementaryInputs c).witness.H))
    (hTests : ∀ k : ℕ, 0 < k → ∀ᶠ m : ℕ in atTop,
      ∀ i : QG.Scalar.Binding.MovingFillingFamilies.RowCell m,
        QG.Scalar.Binding.PrivateModeSelection.Tests (tests k i.val) ((scale m)^(size k))) :
    ∃ S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ,
      (∀ m, ∀ hm : S.first ≤ m, start (S.stage m) ≤ m ∧
        QG.Scalar.Binding.PrivateModeSelection.Uniform (S.family m hm) (fun i => tests (S.stage m) i.val)
          (1 / (scale m)^(accuracy (S.stage m)))) ∧
      let C₀ := max 22 S.C
      ∃ K ≥ (17 : ℝ), ∃ Khead ≥ (1 : ℝ),
      ∃ D : RegisteredClockStarts a A (fun F => (extra F).withPrompt menu),
      ∀ᶠ N : ℕ in atTop,
        QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        releasePromptFloor E ≤ N ∧
        Nonempty (RegisteredFractionInstallation a (D.schedule N)) ∧
        RegisteredOpeningSeparation C₀ N ∧ RegisteredEmission.AllDepths C₀ K N ∧
        RegisteredQuiet.Admitted C₀ N ∧
        5 * ((floor N : ℝ) + 1 / 2) ^ 4 ≤ r N ∧
        RegisteredHead.Rows c N Khead ∧
        (∀ j ≥ N, C₀ ≤ (r j)^(1/10 : ℝ)) ∧
        (∃ T : QG.Scalar.Binding.PrivateBinding.Table S N, ∀ {v : (elementaryInputs c).witness.H.E},
          QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) v →
            (QG.Scalar.Binding.OccupiedReserve.marked T).fixed.fixed v = 0) ∧
        ∀ {x : Realized c} {w : Field x} {f : Factors x}
          (Y : Canonical.BH.System w f J barrier),
          Y.clock.s = D.schedule N → Assigned x f → ∀ (s : Live Y) (U : Opening Y s.val),
            Stored U QG.Scalar.Binding.radiusCalibration τ C₀ → 0 < spacing s.val ∧
              ∃ V : Bodies QG.Scalar.Binding.radiusCalibration U, V.C = C₀ ∧ V.τ = τ := by
  obtain ⟨S, hS⟩ := QG.Scalar.Binding.PrivateModeSelection.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration hτ.1 hτ.2 start accuracy size tests hTests
  let C₀ := max 22 S.C
  have hC₀ : 22 ≤ C₀ := le_max_left _ _
  obtain ⟨K, hK, D, hD⟩ := exists_registeredPricedOpening c a A extra menu E hC₀ hτ
  obtain ⟨Khead, hKhead, hRows⟩ := RegisteredHead.rows c
  obtain ⟨firstHard, hHard⟩ := QG.Scalar.Binding.OccupiedHard.eventually_reserve_fixed_zero
    (x := (elementaryInputs c).witness) QG.Scalar.Binding.radiusCalibration (by norm_num : (0 : ℝ) < 1/20)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨firstPrice, hPrice⟩ := eventually_atTop.mp (hr.eventually
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually_ge_atTop C₀))
  refine ⟨S, hS, K, hK, Khead, hKhead, D, ?_⟩
  filter_upwards [hD, QG.Scalar.Binding.PrivateBinding.eventually_table S, hRows,
    eventually_ge_atTop firstHard, eventually_ge_atTop firstPrice]
    with N hOpen T hNRows hNHard hNPrice
  obtain ⟨hLive, hPrompt, _, hFraction, hSeparation, hDepths, hQuiet, hMoving, _, hBodies⟩ :=
    hOpen
  exact ⟨hLive, hPrompt, hFraction, hSeparation, hDepths, hQuiet, hMoving, hNRows,
    fun j hj => hPrice j (hNPrice.trans hj),
    ⟨T, fun hv => hHard N hNHard (.marked T) hv⟩, hBodies⟩

end QG.Scalar.Integration
