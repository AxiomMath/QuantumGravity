import QG.Scalar.Scattering.Transport.FieldCutChains
import QG.Scalar.Scattering.Transport.FieldPolygonSettings
import QG.Scalar.Scattering.Transport.FieldEmissionLevels

/-! The completed emission unitary on the full clock and defect
enclosures, including all complementary depths. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : Table B} {D : Placement M T} {L : Chart D} (N : Link D L)

theorem FieldCutAction.emission_of_admitted {D₀ W A : ℕ → Op x.H}
    {V : Canonical.BindingRanges.LaterVacancies f D₀ W}
    (D : Canonical.EmissionShift.Data V A)
    (h : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.source.level a.1 (a.2,true)))) :
    FieldCutAction x (unitaryOp f.emission - 1) := by
  have hs := FieldCutAction.levelSum_bool
    (fun a : ℕ × (ℕ × Bool) => D.source.level a.1 a.2)
    (fun a => D.source.projection a.1 a.2) D.source.apart h
    (FieldCutAction.emissionDefect D)
  apply FieldCutAction.of_completion_hasSum f.emission D.source D.target hs
    (FieldCutAction.emissionTarget D)
  intro v
  obtain ⟨z,hz,he⟩ := D.completion v
  have hw : f.emission v - D.IB (D.IZ.toContinuousLinearMap.adjoint v) = f.emission z := by
    rw [he, add_sub_cancel_right]
  rw [hw]
  simpa only [D.targetHead, pullOp, unitaryOp, mul_apply_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.symm_apply_apply,
    add_apply] using hz.mapL (unitaryOp f.emission)

include N in
theorem FieldCutAction.emission (hT : FieldPolygonRegular T)
    (hfinite : ∀ J : ℕ, Finite {s : Live B // s.val.1 < J}) :
    FieldCutAction x (unitaryOp f.emission - 1) :=
  FieldCutAction.emission_of_admitted D.shifts (FieldCutAction.admitted N hT hfinite)

end QG.Scalar.Scattering
