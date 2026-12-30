import QG.Scalar.Integration.Splitting.RegisteredOuterWord
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! Signed total-energy support for the installed two-colour subtraction. -/

noncomputable section

open Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private outer_annulus_of_inverse_transfer
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicTransfer

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

theorem shell_subtraction_signed_annulus
    (h : FromRows c s visible first stage K A near T C B V)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {v : completedHilbert.E}
    (hv : Supported (base c) v (fun _ k _ => Body.energy c k ∈ Icc a b)) (sign : Bool) :
    Supported (base c) ((if sign then V else V.symm) v)
      (fun _ k _ => Body.energy c k ∈ Icc (a/9) (9*b)) := by
  let E := (base c).F.energy
  let Z := if sign then V else V.symm
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hZ (d : ℝ) (hd : 0 < d) (w : completedHilbert.E) (hw : E.P (Iic d) w = w) :
      E.P (Iic (9*d)) (Z w) = Z w ∧ E.P (Iic (9*d)) (Z.symm w) = Z.symm w := by
    have hBoth := h.bands.transfer d hd w hw
    cases sign
    · exact ⟨hBoth.2, hBoth.1⟩
    · exact hBoth
  have hIn : E.P (Icc (c.mass*a) (c.mass*b)) v = v := by
    apply (shell_impulse_mask_fixed (x := base c) completedSectors rfl _ _ v
      (shell_impulse_total_mask (x := base c) measurableSet_Icc v)).mpr
    exact fun n => (hv n).mono fun _ hk σ hσ =>
      ⟨mul_le_mul_of_nonneg_left (hk σ hσ).1 hm.le,
        mul_le_mul_of_nonneg_left (hk σ hσ).2 hm.le⟩
  have hOut := outer_annulus_of_inverse_transfer E Z (r := 9) (by norm_num)
    (fun d hd w hw => (hZ d hd w hw).1) (fun d hd w hw => (hZ d hd w hw).2)
    (mul_pos hm ha) (mul_le_mul_of_nonneg_left hab hm.le) hIn
  have hSupport := (shell_impulse_mask_fixed (x := base c) completedSectors rfl _ _ (Z v)
    (shell_impulse_total_mask (x := base c) measurableSet_Icc (Z v))).mp hOut
  intro n
  refine (hSupport n).mono fun k hk σ hσ => ⟨?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hm
    simpa only [mul_div_assoc] using (hk σ hσ).1
  · apply le_of_mul_le_mul_left _ hm
    simpa only [mul_left_comm (9 : ℝ)] using (hk σ hσ).2

end QG.Scalar.Dynamics.Radiation
