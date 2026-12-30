import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

/-! Quotient calculus for both trace-free angular Ricci rows. -/

noncomputable section

open Filter QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private radialSliceDeriv angularSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterReduced_radial_mul seedMasterReduced_radial_radius
  seedMasterReduced_radial_radiusSq seedMasterReduced_angular_smooth seedMasterReduced_radial_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

theorem seedMaster_backShape_quotient {s V : QuotientPoint → ℝ} {a : QuotientPoint} {k : ℝ}
    (hs : ContDiffAt ℝ 2 s a) (hV : DifferentiableAt ℝ V a) (ha : a.2 ≠ 0)
    (hVr : radialSliceDeriv V a = k) :
    let r := a.2
    let f (q : QuotientPoint) := q.2^2 * s q
    let y (q : QuotientPoint) := q.2 * s q
    (2 * radialSliceDeriv (angularSliceDeriv f) a - 2 * angularSliceDeriv f a / r =
      2*r * radialSliceDeriv (angularSliceDeriv y) a) ∧
    ((V a/r) * radialSliceDeriv (radialSliceDeriv f) a +
        (k/r-3*V a/r^2) * radialSliceDeriv f a + (4*V a/r^3-2*k/r^2) * f a =
      radialSliceDeriv (fun q => q.2*V q*radialSliceDeriv s q) a) := by
  intro r f y
  have hs₀ := hs.differentiableAt two_ne_zero
  have hs₁ := (radialSliceDeriv_contDiffAt (m := 1) hs).differentiableAt_one
  have hfR : radialSliceDeriv f =ᶠ[𝓝 a] fun q => 2*q.2*s q + q.2^2*radialSliceDeriv s q :=
    (hs.eventually (by simp)).mono fun _ hq =>
      seedMasterReduced_radial_radiusSq (hq.differentiableAt two_ne_zero)
  have hfRR : radialSliceDeriv (radialSliceDeriv f) a =
      2*s a + 4*r*radialSliceDeriv s a + r^2*radialSliceDeriv (radialSliceDeriv s) a := by
    rw [seedMasterReduced_radial_congr hfR]
    have h₁ := (seedUpper_sliceR hs₀).fun_mul (hasDerivAt_id' r)
    have h₂ := ((hasDerivAt_id' r).pow 2).fun_mul (seedUpper_sliceR hs₁)
    have h := ((h₁.const_mul 2).fun_add h₂).deriv
    change deriv (fun t => 2*(s (a.1,t)*t) + t^2*radialSliceDeriv s (a.1,t)) r =
      2*(radialSliceDeriv s a*r+s a*1)+(2*r^1*1*radialSliceDeriv s a+r^2*radialSliceDeriv (radialSliceDeriv s) a) at h
    change deriv (fun t => 2*t*s (a.1,t) + t^2*radialSliceDeriv s (a.1,t)) r = _
    rw [show (fun t => 2*t*s (a.1,t) + t^2*radialSliceDeriv s (a.1,t)) =
      (fun t => 2*(s (a.1,t)*t) + t^2*radialSliceDeriv s (a.1,t)) from funext fun t => by ring]
    rw [h]
    ring
  constructor
  · have hU := (seedMasterReduced_angular_smooth hs).differentiableAt_one
    have hfU : angularSliceDeriv f = fun q => q.2^2*angularSliceDeriv s q := by
      funext q
      change deriv (fun u : ℝ => q.2^2 * s (u,q.2)) q.1 = q.2^2 * deriv (fun u : ℝ => s (u,q.2)) q.1
      exact deriv_const_mul_field _
    have hyU : angularSliceDeriv y = fun q => q.2*angularSliceDeriv s q := by
      funext q
      change deriv (fun u : ℝ => q.2 * s (u,q.2)) q.1 = q.2 * deriv (fun u : ℝ => s (u,q.2)) q.1
      exact deriv_const_mul_field _
    rw [hfU,hyU,seedMasterReduced_radial_radiusSq hU,seedMasterReduced_radial_radius hU]
    change 2 * (2*r*angularSliceDeriv s a+r^2*radialSliceDeriv (angularSliceDeriv s) a) -
      2*(r^2*angularSliceDeriv s a)/r =
      2*r*(angularSliceDeriv s a+r*radialSliceDeriv (angularSliceDeriv s) a)
    field_simp [show r ≠ 0 from ha]
    ring
  · have hRV : DifferentiableAt ℝ (fun q : QuotientPoint => q.2*V q) a :=
      differentiableAt_snd.mul hV
    rw [hfRR,hfR.eq_of_nhds,
      seedMasterReduced_radial_mul hRV hs₁,
      seedMasterReduced_radial_radius hV,hVr]
    change (V a/r)*(2*s a+4*r*radialSliceDeriv s a+r^2*radialSliceDeriv (radialSliceDeriv s) a)+
      (k/r-3*V a/r^2)*(2*r*s a+r^2*radialSliceDeriv s a)+(4*V a/r^3-2*k/r^2)*(r^2*s a) =
      (V a+r*k)*radialSliceDeriv s a + r*V a*radialSliceDeriv (radialSliceDeriv s) a
    field_simp [show r ≠ 0 from ha]
    ring

end QG.Scalar.Laboratory
