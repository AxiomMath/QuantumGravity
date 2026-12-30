import QG.Scalar.Dynamics.Radiation.Shifts.ShiftConfined

/-! `sp:II:price-conditions`. Sum the changes in placed coordinates before paying the
inverse placement. The identity term also covers inputs which are outside every tagged row.
-/

noncomputable section
open QG.ScalarModel QG.Witness QG.Boson QG.Recognition QG.Canonical
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {R : ShiftRows c}
  {U V : Unitary completedHilbert completedHilbert}

theorem confined_trans (hu : R.Confined (unitaryOp U - 1))
    (hv : R.Confined (unitaryOp V - 1)) :
    R.Confined (unitaryOp (U.trans V) - 1) := by
  have he : unitaryOp (U.trans V) - 1 = (unitaryOp V - 1) * (unitaryOp U - 1) +
      (unitaryOp V - 1) + (unitaryOp U - 1) := by
    rw [show unitaryOp (U.trans V) = unitaryOp V * unitaryOp U from rfl]
    noncomm_ring
  rw [he]
  exact ((hv.mul hu).add hv).add hu

/-- Both signs of the marked word at its actual place in the factor list. -/
theorem confined_prefix (P E O T B : Unitary completedHilbert completedHilbert)
    (h : ∀ X ∈ [E,O,T,B],
      let Y := (P.symm.trans X).trans P
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)) :
    let Y := P.symm.trans ((((E.trans O).trans T.symm).trans B).trans P)
    R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1) := by
  intro Y
  let Z (U : Unitary completedHilbert completedHilbert) := (P.symm.trans U).trans P
  obtain ⟨he,he'⟩ := h E (by simp)
  obtain ⟨ho,ho'⟩ := h O (by simp)
  obtain ⟨hc,hc'⟩ := h T (by simp)
  obtain ⟨hb,hb'⟩ := h B (by simp)
  have hy : Y = (((Z E).trans (Z O)).trans (Z T).symm).trans
      (Z B) := by
    apply LinearIsometryEquiv.ext
    intro v
    simp only [Y,Z,LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply]
  rw [hy]
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm]
  exact ⟨confined_trans (confined_trans (confined_trans he ho) hc') hb,
    confined_trans hb' (confined_trans hc (confined_trans ho' he'))⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
