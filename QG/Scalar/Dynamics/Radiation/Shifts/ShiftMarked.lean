import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBanks
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftMarked

/-! Enclosures on the six actual chains of a marked opening, before
taking either cut. The clock acts between their original heads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} {O : RegisteredReserveInputs (.marked T)}
    {R : ShiftRows c} {A : Marked.Opening O}

/-- The binding row at fourth-power scale has a single dyadic price
across its compressed strips. Empty strips have zero projection. -/
def bindingIndex (m : ℕ) : ℕ := Nat.log 2 (m^4)

/-- The multiplier assumptions of `sp:II:price-conditions`, on the named enclosures. Copy
depth is arbitrary, including zero on each chain. -/
def MarkedWindows (R : ShiftRows c) (A : Marked.Opening O)
    (P : Unitary completedHilbert completedHilbert) : Prop :=
  ∃ K ≥ (1 : ℝ),
    (∀ d m v, Supported (base c) (P (T.chains.first.level d m v)) (R.Window K (bindingIndex m))) ∧
    (∀ d m i v, Supported (base c) (P (T.chains.assigned.level d (m,i) v))
      (R.Window K (bindingIndex m))) ∧
    (∀ d j v, Supported (base c) (P ((markedMoving O).old.level d j v)) (R.Window K j)) ∧
    (∀ d j v, Supported (base c) (P ((markedMoving O).late.level d j v)) (R.Window K j)) ∧
    (∀ d j side v, Supported (base c) (P (A.bank.source.level d (j,side) v)) (R.Window K j)) ∧
    ∀ d j v, Supported (base c)
      (P ((QG.Scalar.Microscopic.RadialEmissionBank.physicalLevels A.sources true).level d j v)) (R.Window K j)

theorem MarkedWindows.letters (hr : R.Enclosed) (H : A.Bounds) (P : PrincipalFactors c)
    (h : R.MarkedWindows A P.placement.map) :
    let F := A.family H P
    ∀ X ∈ [F.emission.map,F.occupied.map,F.clockRotation.map,F.binding.map],
      R.Both F.placement.map X := by
  obtain ⟨K,hK,hf,ha,ho,hl,hs,ht⟩ := h
  intro F X hX
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact hr.emission A.bank P.placement.map hK A.onDyad hs ht
  · exact hr.moving (markedMoving O) P.placement.map hK ho hl
  · exact hr.signed (Enclosures.marked_clock R A P P.placement.map hK (hl 0) (ht 0))
  · exact hr.binding T.chains P.placement.map bindingIndex hK hf ha

end QG.Scalar.Dynamics.Radiation.ShiftRows
