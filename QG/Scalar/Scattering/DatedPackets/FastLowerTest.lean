import QG.Scalar.Scattering.Collision.Generators.FullDatedEnds
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialReduction

/-! The physical unmarked test on the common lower energy interval. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {w : Field x} {z : Residues p f w} {r s : ℕ}

/-- For input energy below the first mesh edge and on the protected
calibration range, each unmarked end applies the same lower shift and
insertion, conjugated by the free flight at its own date. -/
theorem fastLower_tested (m : Ends z) (R : RadialProduct.Data p A f)
    {W : Windows} {start : ℝ} (hcal : RadialRegistration.Calibrated p A f W start)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (u : Sector r) (v : Sector s) (t : Dates) {D : ℝ}
    (hD : D ≤ 1) (hEdge : D < c.mass * R.M.B)
    (hu : boundedEnergy x D (p.inject r u)) (hv : boundedEnergy x D (p.inject s v)) :
    let shift := delayFreeConjugate x (unitaryOp (R.low.shift.run 1))
    let insert := delayFreeConjugate x (unitaryOp (R.low.insert.run 1))
    tested m none none u v (some t) =
      ⟪insert t.outgoing (shift t.outgoing (p.inject s v)),
        insert t.incoming (shift t.incoming (p.inject r u))⟫_ℂ := by
  intro shift insert
  have hEnd {n : ℕ} (d : ℝ) (q : Sector n)
      (hq : boundedEnergy x D (p.inject n q)) :
      datedEnergyColumn m none d q = insert d (shift d (p.inject n q)) := by
    let b := p.inject n q
    let a := x.F.free d b
    have ha : boundedEnergy x D a := by
      change x.F.energy.P (Iic D) (x.F.free d b) = x.F.free d b
      rw [delayFreeCommutation_of_energyProjection x measurableSet_Iic, hq]
    have hparticle : f.particle.symm a = a :=
      (hcal.fixed a (Or.inr (Or.inl (boundedEnergy_mono hD ha)))).2
    have hlow : x.F.energy.P (Iio (c.mass * R.M.B)) a = a := by
      have hsub : Iic D ⊆ Iio (c.mass * R.M.B) := fun _ he => he.trans_lt hEdge
      calc
        _ = x.F.energy.P (Iio (c.mass * R.M.B)) (x.F.energy.P (Iic D) a) :=
          congrArg (x.F.energy.P (Iio (c.mass * R.M.B))) ha.symm
        _ = x.F.energy.P (Iic D) a := by
          change (x.F.energy.P (Iio (c.mass * R.M.B)) * x.F.energy.P (Iic D)) a = _
          rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iic,
            inter_eq_right.mpr hsub]
        _ = a := ha
    change x.F.free (-d) (x.energyMap a) = _
    rw [hmap, LinearIsometryEquiv.trans_apply, hparticle, Fields.rareReturn_radial_eq_lower R hlow]
    simp only [shift, insert, delayFreeConjugate_apply, LowerClock.Data.apply,
      LinearIsometryEquiv.trans_apply, delay_free_cancel]
    rfl
  rw [tested_datedEnergyColumn, hEnd t.outgoing v hv, hEnd t.incoming u hu]

end QG.Scalar.Scattering
