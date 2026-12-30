import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedSlots

/-! Read the inner pair and cubic slot order of the collision on the field occupation row.
-/

noncomputable section
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Removal

variable (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

/-- The first middle slot is the outgoing inner-pair mode, the second is the incoming
inner-pair mode, and the last three are the cubic order. -/
def responseCalibrationInstalledSlots : Fin (o+1) ⊕ Fin (i+1) ≃ Fin 5 where
  toFun := Sum.elim
    (Fin.cases 0 fun a => ((trialSignedSlots ε) (.inl a)).succ.succ)
    (Fin.cases 1 fun a => ((trialSignedSlots ε) (.inr a)).succ.succ)
  invFun := Fin.cases (.inl 0) <| Fin.cases (.inr 0) fun t =>
    Sum.map Fin.succ Fin.succ ((trialSignedSlots ε).symm t)
  left_inv a := by
    rcases a with a | a <;> induction a using Fin.cases <;> first | rfl | simp
  right_inv t := by
    induction t using Fin.cases with
    | zero => rfl
    | succ t =>
      induction t using Fin.cases with
      | zero => rfl
      | succ t =>
        have he := (trialSignedSlots ε).apply_symm_apply t
        cases h : (trialSignedSlots ε).symm t <;> rw [h] at he <;>
          simp [h, he]

private theorem installedSlots_symm_zero :
    (responseCalibrationInstalledSlots ε).symm 0 = .inl 0 := rfl

private theorem installedSlots_symm_one :
    (responseCalibrationInstalledSlots ε).symm 1 = .inr 0 := rfl

private theorem installedSlots_symm_cubic (t : Fin 3) :
    (responseCalibrationInstalledSlots ε).symm t.succ.succ =
      Sum.map Fin.succ Fin.succ ((trialSignedSlots ε).symm t) := rfl

/-- Cubic outgoing branches are precisely the negative scattering signature slots. -/
theorem responseCalibration_installedSlots_sign (t : Fin 3) :
    responseCalibrationRowSigns (responseCalibrationInstalledSlots ε) (.inr t.succ.succ) = !ε t := by
  rw [responseCalibrationRowSigns, installedSlots_symm_cubic]
  have he := (trialSignedSlots ε).apply_symm_apply t
  cases h : (trialSignedSlots ε).symm t with
  | inl a =>
    rw [h] at he
    rw [← he, trialSignedSlots_negative ε a]
    rfl
  | inr a =>
    rw [h] at he
    rw [← he, trialSignedSlots_positive ε a]
    rfl

/-- Rewrite the total length from the cubic-plus-two ordering to the outside-plus-middle
ordering of the field operators. Both give the same outgoing occupation. -/
def responseCalibrationInstalledOut (u : Modes (o+2)) : Modes (1+(o+1)) :=
  (u.1 ∘ Fin.cast (by omega), u.2 ∘ Fin.cast (by omega))

/-- Read the same incoming occupation in the outside-plus-middle convention. -/
def responseCalibrationInstalledIn (v : Modes (i+2)) : Modes (1+(i+1)) :=
  (v.1 ∘ Fin.cast (by omega), v.2 ∘ Fin.cast (by omega))

theorem responseCalibration_installedSlots_pair_zero (u : Modes (o+2)) (v : Modes (i+2)) :
    responseCalibrationMiddleMode (responseCalibrationInstalledSlots ε)
      (responseCalibrationInstalledOut ε u) (responseCalibrationInstalledIn ε v) 0 =
      (u.1 1, u.2 1) := by
  simp only [responseCalibrationMiddleMode, installedSlots_symm_zero, Sum.elim_inl,
    responseCalibrationInstalledOut, Function.comp_apply]
  rfl

theorem responseCalibration_installedSlots_pair_one (u : Modes (o+2)) (v : Modes (i+2)) :
    responseCalibrationMiddleMode (responseCalibrationInstalledSlots ε)
      (responseCalibrationInstalledOut ε u) (responseCalibrationInstalledIn ε v) 1 =
      (v.1 1, v.2 1) := by
  simp only [responseCalibrationMiddleMode, installedSlots_symm_one, Sum.elim_inr,
    responseCalibrationInstalledIn, Function.comp_apply]
  rfl

theorem responseCalibration_installedSlots_cubic (u : Modes (o+2)) (v : Modes (i+2)) (t : Fin 3) :
    responseCalibrationMiddleMode (responseCalibrationInstalledSlots ε)
      (responseCalibrationInstalledOut ε u) (responseCalibrationInstalledIn ε v) t.succ.succ =
      (trialSignedTail ε u.1 v.1 t, trialSignedTail ε u.2 v.2 t) := by
  simp only [responseCalibrationMiddleMode, trialSignedTail, installedSlots_symm_cubic]
  cases (trialSignedSlots ε).symm t <;>
    simp [responseCalibrationInstalledOut, responseCalibrationInstalledIn]

end QG.Scalar.Fields
