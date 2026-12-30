import QG.Scalar.Integration.Propagation.RegisteredShiftRowWindows
import QG.Scalar.Integration.Propagation.RegisteredShiftCompression
import QG.Scalar.Integration.Placement.RegisteredShiftExchange
import QG.Scalar.Dynamics.Einstein.MarkedWords.BindingConfined
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBanks
import QG.Scalar.Measurements.Laboratory.MotionFactor
import Mathlib.Basic.Denumerable

/-! One enclosed family of shifted rows prices and confines both binding
directions with the actual laboratory exchange, before choosing the marked table. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Witness Boson Fields
open Canonical.BodyPlacement (Supported)
open Canonical.RadialDelay (UpperMesh)
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingVacancyBanks (firstVacancy firstLabel assignedVacancy)
open RegisteredPrincipalVacancies
open QG.Scalar.Dynamics.Radiation (ShiftRows)
open QG.Scalar.Measurements.Laboratory
open private firstLevelStrip from QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyBanks
open private binding_change_confined from QG.Scalar.Dynamics.Einstein.MarkedWords.BindingConfined

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 3500000 in
theorem eventually_laboratory_confined (c : Constants) :
    ∃ R : ShiftRows c, R.Enclosed ∧
      ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
        {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
        (T : QG.Scalar.Binding.PrivateBinding.Table sched N) {P₁ P₂ : ℕ → JointPrice}
        (lab : ElementaryPlan c P₁ P₂) {mesh : UpperMesh}
        (bins : ∀ j, lab.start ≤ j → Bins mesh j),
        (∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) →
          (lab.factor bins).map v = v) ∧
        let P := (lab.factor bins).map
        R.Both P (QG.Scalar.Binding.PrivateBinding.bind T).map ∧
        let Y : Unitary completedHilbert completedHilbert := (P.symm.trans (QG.Scalar.Binding.PrivateBinding.bind T).map).trans P
        R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1) := by
  let order : ResponseRetainedRow ≃ ℕ := nonempty_equiv_of_countable.some
  let w : ℝ → ℝ := fun _ => 1
  have hw : subpower atTop id w 0 := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    simpa only [w, abs_one, id_eq, zero_add] using Real.one_le_rpow hL hε.le
  have hR : Real.exp 1 ≤ Real.exp 1 := le_rfl
  obtain ⟨C, hC, copies, windows⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((binding_copies c hR 1 order w).and (row_windows c hR 1 order hw))).exists
  obtain ⟨K, hK, copies, windows⟩ := ((eventually_ge_atTop (100 : ℝ)).and
    ((copies hC).and (windows hC))).exists
  obtain ⟨B₀, hB₀, copies, windows⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (copies.and windows)).exists
  let R := rows c hC hR 1 order K w
  have enclosure : R.Enclosed := enclosed c hC hR 1 order hK hw
  refine ⟨R, enclosure, ?_⟩
  filter_upwards [windows] with N windows τ sched T P₁ P₂ lab mesh bins
  let P := (lab.factor bins).map
  have off (v : completedHilbert.E)
      (hv : Supported (base c) v (fun n k σ => ¬ R.low n k σ)) : P v = v :=
    motion_fixes_off_shiftLowTest lab bins hK w (patch c C)
      (fun a u => (onSide_laboratoryPatch (base c) mesh a.val).low
        (lab.target_reads bins a u) hK w C) v hv
  have firstFix (m d : ℕ) (v : completedHilbert.E)
      (hv : (firstVacancy (base c) m d).reads v) : P v = v :=
    lab.motion_vacancy bins _ (fun a =>
      QG.Scalar.Binding.VacancyPatchBanks.apart_of_labels (base c) (Patches.strip mesh) Patches.label
        firstLevelStrip firstLabel a.val (m, d)
        (fun k l => Patches.label_ne_firstLabel (a.val, k) ((m, d), l))) hv
  have assignedFix (i m d : ℕ) (v : completedHilbert.E)
      (hv : (assignedVacancy (base c) i m d).reads v) : P v = v := by
    cases d with
    | zero => exact lab.motion_strips bins 0 i (Nat.zero_le i) m v hv
    | succ d =>
        exact lab.motion_vacancy bins _
          (fun a => Patches.patch_apart_assigned (base c) mesh a.val i m (d + 1)) hv
  obtain ⟨fixedRows, _⟩ := windows P off T
  obtain ⟨first, assigned⟩ := copies P firstFix assignedFix T
  have hFirst (d m : ℕ) (v : completedHilbert.E) :
      Supported (base c) (P (T.chains.first.level d m v)) (R.Window B₀ (ShiftRows.bindingIndex m)) := by
    cases d with
    | zero => exact first_head_supported T P m (fixedRows m) v
    | succ d => exact first d m v
  refine ⟨off, ?_, ?_⟩
  · exact enclosure.binding T.chains P ShiftRows.bindingIndex hB₀ hFirst assigned
  · exact binding_change_confined enclosure T.chains P hB₀ hFirst assigned

theorem eventually_laboratory_rows (c : Constants) :
    ∃ R : ShiftRows c, R.Enclosed ∧
      ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
        {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
        (T : QG.Scalar.Binding.PrivateBinding.Table sched N) {P₁ P₂ : ℕ → JointPrice}
        (lab : ElementaryPlan c P₁ P₂) {mesh : UpperMesh}
        (bins : ∀ j, lab.start ≤ j → Bins mesh j),
        (∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) →
          (lab.factor bins).map v = v) ∧
        R.Both (lab.factor bins).map (QG.Scalar.Binding.PrivateBinding.bind T).map := by
  obtain ⟨R, enclosure, confined⟩ := eventually_laboratory_confined c
  refine ⟨R, enclosure, confined.mono ?_⟩
  intro N windows τ sched T P₁ P₂ lab mesh bins
  obtain ⟨off, both, _⟩ := windows T lab bins
  exact ⟨off, both⟩

end QG.Scalar.Integration.RegisteredShift
