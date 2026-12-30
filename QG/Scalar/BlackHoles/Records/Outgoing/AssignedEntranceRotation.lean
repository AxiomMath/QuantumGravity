import QG.ScalarModel.BlackHoles.Rotor

/-! The original field and spectral charts intertwine rotations on the
assigned realization, including the inverse clock rotation. -/

noncomputable section

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {c : Constants} {x : Realized c}

private theorem factors_commute_rotation (f : Factors x) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (U : Unitary x.H x.H)
    (hU : U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding,
      f.clockRotation, f.occupied, f.emission]) (v : x.H.E) :
    U (x.F.boost A v) = x.F.boost A (U v) :=
  (f.symmetries U hU).2.2.2.2 A hA v

theorem assignedReturnFieldChart_commute_rotation {f : Factors x} (hf : Assigned x f)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E) :
    (x.J.trans x.energyMap) (x.F.boost A v) = x.F.boost A ((x.J.trans x.energyMap) v) := by
  have hc (U : Unitary x.H x.H)
      (hU : U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding,
        f.clockRotation, f.occupied, f.emission]) (y : x.H.E) :=
    factors_commute_rotation f A hA U hU y
  have hi (y : x.H.E) :
      f.clockRotation.symm (x.F.boost A y) = x.F.boost A (f.clockRotation.symm y) := by
    apply f.clockRotation.injective
    rw [f.clockRotation.apply_symm_apply, hc f.clockRotation (by simp),
      f.clockRotation.apply_symm_apply]
  rw [hf.2.1, hf.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rw [hc f.emission (by simp), hc f.occupied (by simp), hi, hc f.binding (by simp),
    hc f.placement (by simp), hc f.regular (by simp), hc f.radial (by simp)]

/-- On the same assigned physical realization, the original field
identification intertwines each rest rotation from the ordinary Fock law. -/
theorem assignedPhysicalField_intertwines_rotation {f : Factors x} (hf : Assigned x f)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E) :
    x.Q.boosts A (x.J v) = x.J (x.F.boost A v) := by
  apply x.energyMap.injective
  rw [x.Q.action, x.energyMap.apply_symm_apply]
  change x.F.boost A ((x.J.trans x.energyMap) v) = (x.J.trans x.energyMap) (x.F.boost A v)
  exact (assignedReturnFieldChart_commute_rotation hf A hA v).symm

theorem assignedPhysicalField_intertwines_frame_rotation {f : Factors x} (hf : Assigned x f)
    {D : Mat3} {A : Lorentz} (hA : isRotation A D) (v : x.H.E) :
    x.Q.boosts A (x.J v) = x.J (x.F.boost A v) := by
  apply assignedPhysicalField_intertwines_rotation hf
  apply Prod.ext (hA (1, 0)).1
  ext i
  simpa using (hA (1, 0)).2 i

end QG.Scalar.Records
