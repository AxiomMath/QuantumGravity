import QG.Scalar.Integration.Propagation.RegisteredShiftRowWindows
import QG.Scalar.Integration.Propagation.RegisteredShiftCompression
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedConfined
import Mathlib.Basic.Denumerable

/-! The shifted binding prices also confine the two local binding changes. -/

noncomputable section

open Filter
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Scalar.Fields QG.Scalar.Integration
open QG.Canonical.BodyPlacement (Supported)
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Einstein

open Radiation
open private confined_completion from QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedConfined
open private zero_supported from QG.Scalar.Integration.Placement.RegisteredClockShell

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem binding_change_confined {c : Constants} {rows : ShiftRows c}
    (hEnclosed : rows.Enclosed) {b : Radius} {p : Body.Calibration b} {j : ℕ}
    {G : QG.Scalar.Binding.FixedCompression.Inputs p (elementaryInputs c).witness j}
    (A : QG.Scalar.Binding.BindingChainAssembly.Inputs G) (P : Unitary completedHilbert completedHilbert)
    {K : ℝ} (hK : 1 ≤ K)
    (hFirst : ∀ d m v, Supported (base c) (P (A.first.level d m v))
      (rows.Window K (ShiftRows.bindingIndex m)))
    (hAssigned : ∀ d m i v, Supported (base c) (P (A.assigned.level d (m,i) v))
      (rows.Window K (ShiftRows.bindingIndex m))) :
    let Y := (P.symm.trans (QG.Scalar.Binding.BindingChainAssembly.unitary A)).trans P
    rows.Confined (unitaryOp Y - 1) ∧ rows.Confined (unitaryOp Y.symm - 1) :=
  confined_completion hEnclosed (QG.Scalar.Binding.BindingChainAssembly.completionData A) P
    (rows.binding_series A P ShiftRows.bindingIndex hK (hFirst 0) (hAssigned 0))
    (rows.chain_series A.first P ShiftRows.bindingIndex hK hFirst)
    (rows.chain_series A.assigned P (fun z => ShiftRows.bindingIndex z.1) hK
      (fun d z => hAssigned d z.1 z.2))

/-- On each sufficiently late private table the same rows certify both binding
letters and confine the three identity changes and the binding change. -/
theorem eventually_binding_confined (c : Constants) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N), ∃ rows : ShiftRows c, rows.Enclosed ∧
      rows.Both (LinearIsometryEquiv.refl ℂ completedHilbert.E) (QG.Scalar.Binding.PrivateBinding.bind T).map ∧
      ∀ (V : FactorMap (elementaryBoundary c)), V.map = LinearIsometryEquiv.refl ℂ completedHilbert.E →
        ∀ X ∈ [V.map, V.map, V.map, (QG.Scalar.Binding.PrivateBinding.bind T).map],
          let Y : Unitary completedHilbert completedHilbert := (V.map.symm.trans X).trans V.map
          rows.Confined (unitaryOp Y - 1) ∧ rows.Confined (unitaryOp Y.symm - 1) := by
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
  obtain ⟨hCopies, hAssigned⟩ := copies P (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) T
  have hFirst (d m : ℕ) (v : completedHilbert.E) :
      Supported (base c) (P (T.chains.first.level d m v)) (rows.Window B₀ (ShiftRows.bindingIndex m)) := by
    cases d with
    | zero => exact RegisteredShift.first_head_supported T P m (hFixed m) v
    | succ d => exact hCopies d m v
  refine ⟨rows, hEnclosed, hEnclosed.binding T.chains P ShiftRows.bindingIndex hB₀ hFirst hAssigned, ?_⟩
  intro V hV
  let binding : Unitary completedHilbert completedHilbert := (QG.Scalar.Binding.PrivateBinding.bind T).map
  let confined (placement : Unitary completedHilbert completedHilbert) : Prop :=
    ∀ X ∈ [placement, placement, placement, binding],
      let Y := (placement.symm.trans X).trans placement
      rows.Confined (unitaryOp Y - 1) ∧ rows.Confined (unitaryOp Y.symm - 1)
  change confined V.map
  have hVP : (show Unitary completedHilbert completedHilbert from V.map) = P := hV
  apply (congrArg confined hVP).mpr
  intro X hX
  have hChange : X = P ∨ X = binding := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, ← or_assoc, or_self] using hX
  rcases hChange with hIdentity | hBinding
  · have hZero : rows.Confined (0 : Op completedHilbert) := by
      refine ⟨1, le_rfl, ?_⟩
      intro A _ v _
      rw [zero_apply]
      exact zero_supported _
    have hId : (P.symm.trans P).trans P = P := rfl
    have hSymm : P.symm = P := rfl
    have hOp : unitaryOp P = (1 : Op completedHilbert) := by ext1 v; rfl
    rw [hIdentity, hId]
    simpa only [hSymm, hOp, sub_self] using And.intro hZero hZero
  · rw [hBinding]
    exact binding_change_confined hEnclosed T.chains P hB₀ hFirst hAssigned

end QG.Scalar.Dynamics.Einstein
