import QG.Scalar.Integration.Propagation.RegisteredShiftRowWindows
import QG.Scalar.Integration.Propagation.RegisteredShiftCompression
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBanks
import Mathlib.Basic.Denumerable

/-! Both binding directions have shifted prices before choosing a clock. -/

noncomputable section

open Filter
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Scalar.Fields
open QG.Scalar.Integration

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

theorem eventually_binding_rows (c : Constants) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N), ∃ rows : ShiftRows c, rows.Enclosed ∧
      rows.Both (LinearIsometryEquiv.refl ℂ completedHilbert.E) (QG.Scalar.Binding.PrivateBinding.bind T).map := by
  let order := @Denumerable.eqv ResponseRetainedRow (Denumerable.ofEncodableOfInfinite _)
  let w : ℝ → ℝ := fun _ => 1
  have hw : subpower atTop id w 0 := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    simpa only [w, abs_one, id_eq, zero_add] using Real.one_le_rpow hL hε.le
  have hR : Real.exp 1 ≤ Real.exp 1 := le_rfl
  obtain ⟨C, hC, copies, windows⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((RegisteredShift.binding_copies c hR 1 order w).and
      (RegisteredShift.row_windows c hR 1 order hw))).exists
  obtain ⟨K, hK, copies, windows⟩ := ((eventually_ge_atTop (100 : ℝ)).and
    ((copies hC).and (windows hC))).exists
  obtain ⟨B₀, hB₀, copies, windows⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (copies.and windows)).exists
  let P := LinearIsometryEquiv.refl ℂ completedHilbert.E
  let rows := RegisteredShift.rows c hC hR 1 order K w
  have hEnclosed : rows.Enclosed := RegisteredShift.enclosed c hC hR 1 order hK hw
  filter_upwards [windows] with N windows τ sched T
  obtain ⟨hFixed, _⟩ := windows P (fun _ _ => rfl) T
  obtain ⟨hFirst, hAssigned⟩ := copies P (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) T
  refine ⟨rows, hEnclosed, hEnclosed.binding T.chains P ShiftRows.bindingIndex hB₀ ?_ hAssigned⟩
  intro d m v
  cases d with
  | zero => exact RegisteredShift.first_head_supported T P m (hFixed m) v
  | succ d => exact hFirst d m v

end QG.Scalar.Dynamics.Radiation
