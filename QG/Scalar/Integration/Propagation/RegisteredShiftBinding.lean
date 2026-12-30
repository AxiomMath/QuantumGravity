import QG.Scalar.Integration.Propagation.RegisteredShiftWindows
import QG.Scalar.Integration.Propagation.RegisteredShiftStrips
import QG.Scalar.Integration.Placement.RegisteredClockShell
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftMarked

/-! Both series of binding copies on the marked table, including
all assigned heads and empty strips. Only the original body row
of the first chain needs the separate filling estimate. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Witness Boson Fields
open QG.Scalar.Binding.BindingVacancyBanks (firstVacancy assignedVacancy)
open Canonical.BodyPlacement (Supported)
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Radiation.ShiftRows (bindingIndex)
open private zero_supported from QG.Scalar.Integration.Placement.RegisteredClockShell

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {R₀ : ℝ}

theorem binding_copies (c : Constants) (hR : Real.exp 1 ≤ R₀)
    (top : ℝ) (order : ResponseRetainedRow ≃ ℕ) (w : ℝ → ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ hC : 1 ≤ C, ∀ᶠ K : ℝ in atTop, ∀ᶠ B₀ : ℝ in atTop,
      let R := rows c hC hR top order K w
      ∀ (P : Unitary completedHilbert completedHilbert),
        (∀ m d v, (firstVacancy (base c) m d).reads v → P v = v) →
        (∀ i m d v, (assignedVacancy (base c) i m d).reads v → P v = v) →
      ∀ {n : ℕ} {τ : ℝ} {S : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
        (T : QG.Scalar.Binding.PrivateBinding.Table S n),
        (∀ d m v, Supported (base c) (P (T.chains.first.level (d+1) m v))
          (R.Window B₀ (bindingIndex m))) ∧
        ∀ d m i v, Supported (base c) (P (T.chains.assigned.level d (m,i) v))
          (R.Window B₀ (bindingIndex m)) := by
  filter_upwards [vacancy_windows c (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 12)
    hR top order w] with C hC₀ hC
  filter_upwards [hC₀ hC] with K hK
  filter_upwards [hK] with B₀ win R P first assigned n τ S T
  constructor
  · intro d m v
    rcases first_level_strip T.chains m d v with zero | ⟨read, price⟩
    · erw [zero, P.map_zero]
      exact zero_supported _
    rw [first m d _ read]
    refine (win (bindingIndex m) read).1 (onSide_firstVacancy (base c) m d) ?_
    have hr : 0 ≤ r (bindingIndex m) ^ (5/3 : ℝ) := Real.rpow_nonneg
      (by unfold r; positivity) _
    exact price.trans (Icc_subset_Icc (mul_le_of_le_one_left hr (by norm_num)) le_rfl)
  · intro d m i v
    rcases assigned_level_strip T.chains m i d v with zero | ⟨read, price⟩
    · erw [zero, P.map_zero]
      exact zero_supported _
    rw [assigned i m d _ read]
    refine (win (bindingIndex m) read).2 (onSide_assignedVacancy (base c) i m d) ?_
    have hr : 0 ≤ r (bindingIndex m) := by unfold r; positivity
    exact price.trans (Icc_subset_Icc (by rw [one_div, inv_mul_eq_div]; exact le_rfl)
      (mul_le_mul_of_nonneg_right (by norm_num) hr))

end QG.Scalar.Integration.RegisteredShift
