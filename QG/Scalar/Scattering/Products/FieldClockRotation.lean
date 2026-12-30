import QG.Scalar.Scattering.Products.FieldClockImage
import QG.Scalar.Scattering.Transport.FieldEmissionLevels
import QG.Scalar.Scattering.Transport.FieldEmissionFixed

/-! Both legs of the clock rotation belong to the sum of the late
heads and the target vacancy levels. No bound on the rotation angle
is needed for the cut test. -/

noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c}

/-- A unitary fixing the complementary vectors has its entire
displacement in the tested self-adjoint range. -/
theorem FieldCutAction.of_rest (U : Unitary x.H x.H) {P : Op x.H}
    (hp : IsSelfAdjoint P) (hP : FieldCutAction x P)
    (h : ∀ v, U (v - P v) = v - P v) :
    FieldCutAction x (unitaryOp U - 1) := by
  have he : P * (unitaryOp U - 1) = unitaryOp U - 1 := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    change ⟪w, P (U v - v)⟫_ℂ = ⟪w, U v - v⟫_ℂ
    have hz : ⟪w - P w, U v - v⟫_ℂ = 0 := by
      rw [inner_sub_right, ← h w, U.inner_map_map, h w, sub_self]
    rw [inner_sub_left, sub_eq_zero] at hz
    rw [← P.adjoint_inner_left, hp.adjoint_eq, hz]
  exact he ▸ hP.mul (unitaryOp U - 1)

private theorem fieldCutLevelSum_zero {H : Hilbert} {ι : Type}
    (P : ι → Op H) (hp : ∀ i, Body.project (P i))
    (ha : Pairwise fun i j => P i * P j = 0)
    (Z : Op H) (hz : ∀ i, P i * Z = 0) :
    fieldCutLevelSum P * Z = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hs : HasSum (fun i => P i (Z v)) (0 : H.E) :=
    hasSum_zero.congr_fun fun i => DFunLike.congr_fun (hz i) v
  exact (fieldCutLevelSum_hasSum P hp ha (Z v)).unique hs

variable {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F} {b : Radius}
    {p : Body.Calibration b} {M : Body.Assignment f p} {T : Table B}

theorem FieldCutAction.clockRotation (D : Placement M T)
    (hLate : FieldCutAction x (fieldCutLevelSum D.Q)) :
    FieldCutAction x (unitaryOp f.clockRotation - 1) := by
  let Q := fieldCutLevelSum D.Q
  let Y (a : ℕ × ℕ) := D.shifts.target.level a.1 a.2
  let R := fieldCutLevelSum Y
  have hQ : IsSelfAdjoint Q := (fieldCutLevelSum_project D.Q).1
  have hR : IsSelfAdjoint R := (fieldCutLevelSum_project Y).1
  have hY (a : ℕ × ℕ) : Body.project (Y a) := D.shifts.target.projection a.1 a.2
  have hRQ (i : ℕ) : R * D.Q i = 0 :=
    fieldCutLevelSum_zero Y hY D.shifts.target.apart _ fun a =>
      fieldClockTarget_apart D (fieldEmission_fixed_target D.shifts) i a.1 a.2
  have hQR (i : ℕ) : D.Q i * R = 0 := by
    simpa only [star_mul, (D.late i).1.star_eq, hR.star_eq, star_zero] using
      congrArg star (hRQ i)
  have hQR' : Q * R = 0 := fieldCutLevelSum_zero D.Q D.late D.apart R hQR
  apply FieldCutAction.of_rest f.clockRotation (hQ.add hR)
    (hLate.add (FieldCutAction.emissionTarget D.shifts))
  intro v
  apply D.rest
  intro j
  have hI : R * D.I j = D.I j := by
    have he : Y (0,j) * D.I j = D.I j := ContinuousLinearMap.ext (fieldClockImage_target D j)
    have ht : R * Y (0,j) = Y (0,j) := by
      simpa only [star_mul, (fieldCutLevelSum_project Y).1.star_eq, (hY (0,j)).1.star_eq] using
        congrArg star (fieldCutLevelSum_recover Y (0,j) (hY (0,j)))
    calc
      R * D.I j = R * (Y (0,j) * D.I j) := by rw [he]
      _ = D.I j := by rw [← mul_assoc, ht, he]
  have hI' : (D.I j).adjoint * R = (D.I j).adjoint := by
    simpa only [star_mul, hR.star_eq, star_eq_adjoint] using congrArg star hI
  have hzero : (D.I j).adjoint * Q = 0 := by
    have h : R * Q = 0 := by
      simpa only [star_mul, hR.star_eq, hQ.star_eq, star_zero] using congrArg star hQR'
    rw [← hI', mul_assoc, h, mul_zero]
  have hfirst : D.Q j * (Q + R) = D.Q j := by
    rw [mul_add, hQR, add_zero]
    exact fieldCutLevelSum_recover D.Q j (D.late j)
  have hsecond : (D.I j).adjoint * (Q + R) = (D.I j).adjoint := by
    rw [mul_add, hzero, zero_add, hI']
  exact ⟨by rw [map_sub, sub_eq_zero]; exact (DFunLike.congr_fun hfirst v).symm,
    by rw [map_sub, sub_eq_zero]; exact (DFunLike.congr_fun hsecond v).symm⟩

end QG.Scalar.Scattering
