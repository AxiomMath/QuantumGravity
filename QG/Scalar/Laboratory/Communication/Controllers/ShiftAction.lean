import QG.Scalar.Laboratory.Communication.Controllers.FrameMotion

/-! The exact translation action at scale one on the realized Fock space. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition
open private translation translation_apply from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private boost_character from QG.Scalar.Laboratory.Communication.Controllers.FrameMotion

set_option autoImplicit false

variable {c : Constants}

theorem shift_zero (x : Realized c) (v : x.H.E) : shiftOrigin x 1 0 v = v := by
  rw [shiftOrigin, smul_zero, show ((0,0) : Four) = 0 from rfl, charZero, boundedOne]

theorem shift_add (x : Realized c) (a b : Space3) (v : x.H.E) :
    shiftOrigin x 1 a (shiftOrigin x 1 b v) = shiftOrigin x 1 (a+b) v := by
  let p : Four := (0, c.length • a)
  let q : Four := (0, c.length • b)
  have hAdd : p + q = (0, c.length • (a+b)) := by
    simp [p, q, smul_add]
  simp only [shiftOrigin, one_mul]
  change x.F.charge.bounded (character c.hbar p) (x.F.charge.bounded (character c.hbar q) v) = _
  rw [boundedMul x.F.charge (charBB c.hbar p) (charBB c.hbar q), ← charAdd, hAdd]

theorem shift_inner (x : Realized c) (a : Space3) (u v : x.H.E) :
    ⟪shiftOrigin x 1 a u, shiftOrigin x 1 a v⟫_ℂ = ⟪u,v⟫_ℂ := by
  simp only [shiftOrigin, ← translation_apply, LinearIsometryEquiv.inner_map_map]

theorem shift_rest (x : Realized c) (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (a : Space3) (v : x.H.E) :
    x.F.boost A (shiftOrigin x 1 a v) =
      shiftOrigin x 1 ((QG.Scalar.Binding.vacancyLorentzRotation A hA).val a) (x.F.boost A v) := by
  rw [shiftOrigin, shiftOrigin, boost_character, QG.Scalar.Binding.vacancyLorentzRotation_apply A hA, map_smul]

end QG.Scalar.Measurements.Laboratory
