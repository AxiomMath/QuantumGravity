import QG.Scalar.Integration.Placement.RegisteredOpeningSelection
import QG.Scalar.Integration.Placement.RegisteredOpeningGraphs
import QG.Scalar.Integration.Propagation.RegisteredQuietAdmitted

/-! One schedule, one opening floor and one emission price, including
the moving mesh scale test on the same fixed table. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson Canonical
open Records (releasePromptFloor)
open QG.Scalar.Microscopic.PhysicalLargeBodyOpening (Stored)
open Canonical.BH.IdleLaw (Live Opening Bodies)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

theorem eventually_registeredMovingFloor :
    ∀ᶠ N : ℕ in atTop, 5 * ((floor N : ℝ) + 1 / 2) ^ 4 ≤ r N := by
  have ht : Tendsto (fun j : ℕ => 80 * ((j : ℝ) ^ 4 / r j)) atTop (𝓝 0) := by
    simpa only [mul_zero, r] using
      (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).const_mul 80
  filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_ge_atTop 1024] with N h hN
  have hR : 0 < r N := by unfold r; positivity
  have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  rw [floor, max_eq_right hN]
  rw [← mul_div_assoc, div_lt_iff₀ hR, one_mul] at h
  calc
    _ ≤ 5 * (2 * (N : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by norm_num)
    _ = 80 * (N : ℝ) ^ 4 := by ring
    _ ≤ _ := h.le

/-- The price is fixed before choosing the schedule floor. All the
tests are eventual so any further finite family of floors can be met. -/
theorem exists_registeredPricedOpening {J : ℝ} {barrier : Barrier}
    (c : Constants) (a : Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (menu : ℕ → Finset Wave) (E : Canonical.Aperture.Family barrier)
    {C τ : ℝ} (hC : 22 ≤ C) (hτ : τ ∈ Ioc 0 (1/2048)) :
    ∃ K ≥ (17 : ℝ), ∃ D : RegisteredClockStarts a A (fun S => (extra S).withPrompt menu),
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        releasePromptFloor E ≤ N ∧ RegisteredFixedExclusion c N ∧
        Nonempty (RegisteredFractionInstallation a (D.schedule N)) ∧
        RegisteredOpeningSeparation C N ∧ RegisteredEmission.AllDepths C K N ∧
        RegisteredQuiet.Admitted C N ∧
        5 * ((floor N : ℝ) + 1 / 2) ^ 4 ≤ r N ∧
        Nonempty (QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ) ∧
        ∀ {x : Realized c} {w : Field x} {f : Factors x}
          (Y : Canonical.BH.System w f J barrier),
          Y.clock.s = D.schedule N → Assigned x f → ∀ (s : Live Y) (U : Opening Y s.val),
            Stored U QG.Scalar.Binding.radiusCalibration τ C → 0 < spacing s.val ∧
              ∃ V : Bodies QG.Scalar.Binding.radiusCalibration U, V.C = C ∧ V.τ = τ := by
  obtain ⟨K, hK, hband⟩ := RegisteredEmission.eventually_admitted_band C
  obtain ⟨D, hD⟩ := exists_registeredOpening c a A extra menu E hC hτ
  refine ⟨K, hK, D, ?_⟩
  filter_upwards [hD, hband, RegisteredQuiet.eventually_admitted C,
    eventually_registeredMovingFloor] with N hN hb ha hm
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hN
  exact ⟨h₁, h₂, h₃, h₄, h₅, hb, ha, hm, h₆⟩

end QG.Scalar.Integration
