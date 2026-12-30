import QG.Scalar.Scattering.Transport.FieldPlacement
import QG.Scalar.Scattering.DatedPackets.FastLowerTest
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

/-! The two low-energy replacements at a single dated end. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {w : Field x} {z : Residues p f w}

open private lowerClock_free_boundedEnergy lowerClock_free_finiteCount
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

private theorem datedFlight_radial (R : RadialProduct.Data p A f) {D : ℝ}
    (hEdge : D < c.mass * R.M.B) (t : ℝ) (v : x.H.E) (hv : boundedEnergy x D v) :
    let shift := delayFreeConjugate x (unitaryOp (R.low.shift.run 1))
    let insert := delayFreeConjugate x (unitaryOp (R.low.insert.run 1))
    x.F.free (-t) (f.radial (x.F.free t v)) = insert t (shift t v) := by
  intro shift insert
  let a := x.F.free t v
  have ha := lowerClock_free_boundedEnergy t hv
  have hlow : x.F.energy.P (Iio (c.mass * R.M.B)) a = a := by
    have hsub : Iic D ⊆ Iio (c.mass * R.M.B) := fun _ he => he.trans_lt hEdge
    calc
      _ = x.F.energy.P (Iio (c.mass * R.M.B)) (x.F.energy.P (Iic D) a) :=
        congrArg (x.F.energy.P (Iio (c.mass * R.M.B))) ha.symm
      _ = x.F.energy.P (Iic D) a := by
        change (x.F.energy.P (Iio (c.mass * R.M.B)) * x.F.energy.P (Iic D)) a = _
        rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_right.mpr hsub]
      _ = a := ha
  change x.F.free (-t) (f.radial a) = _
  rw [Fields.rareReturn_radial_eq_lower R hlow]
  simp only [a, shift, insert, delayFreeConjugate_apply, LowerClock.Data.apply,
    LinearIsometryEquiv.trans_apply, delay_free_cancel]
  rfl

/-- First approximate the pulled-back marked column before placement.
After the inner rotation and the inverse flight, approximate again before
the outer rotation and the lower radial action. Both errors have unit cost. -/
theorem datedFlight_cut (M : Ends z) (R : RadialProduct.Data p A f) (ha : Assigned x f)
    (Z Q : Unitary x.H x.H) (hreg : f.regular = Z.trans Q) {D : ℝ} {N : ℕ}
    (hEdge : D < c.mass * R.M.B)
    (hfix : ∀ L ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x D v → finiteCount x N v → L v = v)
    {n : ℕ} (j : Fin n → MarkKind) (t : ℝ) (u : Sector n) (a b : x.H.E)
    (haE : boundedEnergy x D a) (haN : finiteCount x N a)
    (hbE : boundedEnergy x D b) (hbN : finiteCount x N b) :
    let shift := delayFreeConjugate x (unitaryOp (R.low.shift.run 1))
    let insert := delayFreeConjugate x (unitaryOp (R.low.insert.run 1))
    ‖datedEnergyColumn M (some j) t u - insert t (shift t b)‖ ≤
      ‖x.J.symm (M.C n j t u) - a‖ + ‖x.F.free (-t) (Z a) - b‖ := by
  intro shift insert
  let v := x.J.symm (M.C n j t u)
  let Ψ (q : x.H.E) := x.F.free (-t) (f.radial (Q q))
  let Φ (q : x.H.E) := Ψ (Z (fieldPlacement f q))
  have hcolumn : datedEnergyColumn M (some j) t u = Φ v := by
    have he := congrArg (x.F.free (-t)) (fieldPlacement_spectral ha v)
    simpa only [v, Φ, Ψ, hreg, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, datedEnergyColumn, Ends.column] using he
  have hplaced : fieldPlacement f a = a := by
    simp only [fieldPlacement, LinearIsometryEquiv.trans_apply,
      hfix f.emission (by simp) a haE haN, hfix f.occupied (by simp) a haE haN,
      hfix f.clockRotation.symm (by simp) a haE haN, hfix f.binding (by simp) a haE haN,
      hfix f.placement (by simp) a haE haN]
  have hQ : Q (x.F.free t b) = x.F.free t b :=
    hfix Q (by simp) _ (lowerClock_free_boundedEnergy t hbE) (lowerClock_free_finiteCount t hbN)
  have htarget : Ψ (x.F.free t b) = insert t (shift t b) := by
    simpa only [Ψ, hQ, shift, insert] using datedFlight_radial R hEdge t b hbE
  have hfirst : ‖Φ v - Φ a‖ = ‖v - a‖ := by
    simp only [Φ, Ψ, ← map_sub, free_norm, LinearIsometryEquiv.norm_map]
  have hsecond : ‖Φ a - Ψ (x.F.free t b)‖ = ‖x.F.free (-t) (Z a) - b‖ := by
    have hinv : x.F.free (-t) (x.F.free t b) = b := by
      simpa only [neg_neg] using delay_free_cancel x (-t) b
    calc
      _ = ‖Z a - x.F.free t b‖ := by
        simp only [Φ, Ψ, hplaced, ← map_sub, free_norm, LinearIsometryEquiv.norm_map]
      _ = _ := by rw [← free_norm (-t) (Z a - x.F.free t b), map_sub, hinv]
  rw [hcolumn, ← htarget, ← hfirst, ← hsecond]
  simpa only [dist_eq_norm] using dist_triangle (Φ v) (Φ a) (Ψ (x.F.free t b))

/-- The unmarked dated column is exactly the lower shift followed by the
lower insertion on the protected calibration range. -/
theorem datedFlight_free (M : Ends z) (R : RadialProduct.Data p A f)
    {W : Windows} {start : ℝ} (hcal : RadialRegistration.Calibrated p A f W start)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    {n : ℕ} (t : ℝ) (u : Sector n) {D : ℝ}
    (hD : D ≤ 1) (hEdge : D < c.mass * R.M.B)
    (hu : boundedEnergy x D (p.inject n u)) :
    let shift := delayFreeConjugate x (unitaryOp (R.low.shift.run 1))
    let insert := delayFreeConjugate x (unitaryOp (R.low.insert.run 1))
    datedEnergyColumn M none t u = insert t (shift t (p.inject n u)) := by
  intro shift insert
  let a := x.F.free t (p.inject n u)
  have ha := lowerClock_free_boundedEnergy t hu
  have hparticle : f.particle.symm a = a :=
    (hcal.fixed a (Or.inr (Or.inl (boundedEnergy_mono hD ha)))).2
  change x.F.free (-t) (x.energyMap a) = _
  rw [hmap, LinearIsometryEquiv.trans_apply, hparticle]
  exact datedFlight_radial R hEdge t (p.inject n u) hu

end QG.Scalar.Scattering
