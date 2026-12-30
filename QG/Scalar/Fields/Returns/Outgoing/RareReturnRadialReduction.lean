import QG.Canonical.RadialProduct
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! The installed radial map and its inverse on the reducing lower interval. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel
open QG.Canonical
open QG.Canonical.LowerClock (low)
open QG.Scalar.Scattering (lowerClock_displacement_symm)
open private response_lower_displacement_of_fixes from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}
variable (R : RadialProduct.Data p A f)

private theorem rareReturn_lower_displacement (v : x.H.E) :
    low x (c.mass * R.M.B) (R.low.apply v - v) = R.low.apply v - v := by
  apply response_lower_displacement_of_fixes
  intro u
  rw [LowerClock.Data.apply, LinearIsometryEquiv.trans_apply,
    (R.lowOutside u).1, (R.lowOutside u).2]

private theorem rareReturn_lower_preserves_below {B : ℝ} (U : Unitary x.H x.H)
    (hU : ∀ v, low x B (U v - v) = U v - v) {v : x.H.E}
    (hv : x.F.energy.P (Iio B) v = v) : x.F.energy.P (Iio B) (U v) = U v := by
  have hmul : x.F.energy.P (Iio B) * low x B = low x B := by
    unfold low
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Ioo,
      inter_eq_right.mpr (fun _ he => he.2)]
  have hd : x.F.energy.P (Iio B) (U v - v) = U v - v := by
    calc
      _ = (x.F.energy.P (Iio B) * low x B) (U v - v) :=
        congrArg (x.F.energy.P (Iio B)) (hU v).symm
      _ = _ := (congrArg (fun P : Op x.H => P (U v - v)) hmul).trans (hU v)
  simpa only [map_sub, hv, sub_left_inj] using hd

/-- On the open lower interval, the installed radial product equals the
installed lower insertion after the installed hard shift. -/
theorem rareReturn_radial_eq_lower {v : x.H.E}
    (hv : x.F.energy.P (Iio (c.mass * R.M.B)) v = v) : f.radial v = R.low.apply v := by
  have hout := rareReturn_lower_preserves_below R.low.apply (rareReturn_lower_displacement R) hv
  have hp : R.pulse.apply v = v := by simpa only [hv] using R.pulseBelow v
  obtain ⟨_, _, hf⟩ := R.upper.below v
  obtain ⟨hi, hs, _⟩ := R.upper.below (R.low.apply v)
  rw [R.product v, hp, show R.upper.fit.map v = v by simpa only [hv] using hf,
    show R.upper.frame.swap (R.low.apply v) = R.low.apply v by simpa only [hout] using hs]
  simpa only [hout] using hi

/-- The same lower interval is reducing for the inverse. Both reductions
use the lower factors stored in the same `RadialProduct.Data`. -/
theorem rareReturn_radial_symm_eq_lower {v : x.H.E}
    (hv : x.F.energy.P (Iio (c.mass * R.M.B)) v = v) :
    f.radial.symm v = R.low.apply.symm v := by
  have hlow := rareReturn_lower_preserves_below R.low.apply.symm
    (lowerClock_displacement_symm _ (rareReturn_lower_displacement R)) hv
  apply f.radial.injective
  rw [f.radial.apply_symm_apply, rareReturn_radial_eq_lower R hlow,
    R.low.apply.apply_symm_apply]

end QG.Scalar.Fields
