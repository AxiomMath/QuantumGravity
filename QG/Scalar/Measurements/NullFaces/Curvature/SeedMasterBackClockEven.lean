import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTime
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMonopole

/-! The even clock row from the physical temporal momentum rate. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterBackMonopole_angular_congr
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMonopole
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def backClockRate (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (a : ℝ) (q : QuotientPoint) : Prop :=
  let r := q.2
  let k := P.fields.k q
  let V := P.fields.V q
  let f := radialSliceDeriv P.fields.φ q
  let g := r * angularSliceDeriv P.fields.φ q
  let D := V/r
  let κ := angularSliceDeriv P.fields.k q / k
  let α := a*k/(2*r)
  let h := c.gamma*r^2*f^2/4
  let W := (a+1)*r*k+(h-3)*V
  let P₀ := 2*g-V*f
  let Z (q' : QuotientPoint) := q'.2 * v.scalar q'
  let Q (q' : QuotientPoint) := seedMasterReducedQ P v.shift q' + q'.2^2 * v.lapse q'
  let v₀ (q' : QuotientPoint) := v.clock q' - P.fields.V q' * v.lapse q'
  angularSliceDeriv v₀ q =
    -a*r^2*angularSliceDeriv v.shift q + (a*r^2*(κ+α) - a/2*W)*v.shift q -
      c.gamma/2*g^2*v.lapse q + a/2*D*(k/r^2)*Q q +
      (κ+α-c.gamma/2*f*g)*v₀ q +
      (c.gamma/2)*(P₀*angularSliceDeriv Z q - D*g*radialSliceDeriv Z q + V*g/r^2*Z q)

private theorem backClockRate_flat (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (a : ℝ) {q : QuotientPoint} (hφ : P.fields.φ =ᶠ[𝓝 q] 0)
    (hShift : v.shift = 0) (hLapse : v.lapse = 0) (hClock : v.clock = 0) :
    backClockRate v P a q := by
  have hφu : angularSliceDeriv P.fields.φ q = 0 := by
    rw [seedMasterBackMonopole_angular_congr hφ]
    simp [angularSliceDeriv]
  have hφr : radialSliceDeriv P.fields.φ q = 0 := by
    rw [seedMasterReduced_radial_congr hφ]
    simp [radialSliceDeriv]
  have hZero : (fun q' => v.clock q' - P.fields.V q' * v.lapse q') = 0 := by
    funext q'
    simp [hClock, hLapse]
  dsimp only [backClockRate]
  rw [hZero, hShift, hLapse, hφu, hφr]
  simp [angularSliceDeriv, radialSliceDeriv, seedMasterReducedQ, hClock]

private theorem backClock_even_of_rate (v : SeedMasterAmplitude)
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H : Harmonics) {j : ModeIndex} (O : Space3 ≃ₗᵢ[ℝ] Space3) (hj : j.type ≠ .odd)
    {q : QuotientPoint} (hq : q ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt q)
    (hRate : backClockRate v P (angular j) q) :
    let d := P.realize hχ hz
    let T := seedMasterBackResidual d (v.metric P H j) O (facePastArealPole q.1 q.2)
    T 0 1 = 0 → T 0 0 = 0 := by
  obtain ⟨u,r⟩ := q
  intro d T h01
  let q := (u,r)
  let a := angular j
  let k := P.fields.k q
  let V := P.fields.V q
  let f := radialSliceDeriv P.fields.φ q
  let g := r*angularSliceDeriv P.fields.φ q
  let D := V/r
  let κ := angularSliceDeriv P.fields.k q / k
  let α := a*k/(2*r)
  let h := c.gamma*r^2*f^2/4
  let W := (a+1)*r*k+(h-3)*V
  let P₀ := 2*g-V*f
  let Z (q' : QuotientPoint) := q'.2 * v.scalar q'
  let Q (q' : QuotientPoint) := seedMasterReducedQ P v.shift q' + q'.2^2 * v.lapse q'
  let v₀ (q' : QuotientPoint) := v.clock q' - P.fields.V q' * v.lapse q'
  let Y := seedMasterSphereScalar H j O (facePastArealPole u r)
  have hr : r ≠ 0 := (d.chart.2.2.2 q hq).2.1.ne'
  have hψ := hv.2.1.differentiableAt (by simp)
  have hZu : angularSliceDeriv Z q = r * angularSliceDeriv v.scalar q := by
    have hd := ((seedUpper_sliceU hψ).const_mul r).deriv
    exact hd
  have hZr : radialSliceDeriv Z q = v.scalar q + r * radialSliceDeriv v.scalar q := by
    have hd := ((hasDerivAt_id' r).mul (seedUpper_sliceR hψ)).deriv
    rw [one_mul] at hd
    exact hd
  have hScalar : P₀ * angularSliceDeriv Z q - D*g*radialSliceDeriv Z q + V*g/r^2*Z q =
      P₀*r*angularSliceDeriv v.scalar q - V*g*radialSliceDeriv v.scalar q := by
    rw [hZu, hZr]
    change P₀*(r*angularSliceDeriv v.scalar q) - (V/r)*g*(v.scalar q+r*radialSliceDeriv v.scalar q) +
      V*g/r^2*(r*v.scalar q) = _
    field_simp [hr]
    ring
  change angularSliceDeriv v₀ q =
    -a*r^2*angularSliceDeriv v.shift q + (a*r^2*(κ+α) - a/2*W)*v.shift q -
      c.gamma/2*g^2*v.lapse q + a/2*D*(k/r^2)*Q q +
      (κ+α-c.gamma/2*f*g)*v₀ q +
      (c.gamma/2)*(P₀*angularSliceDeriv Z q - D*g*radialSliceDeriv Z q + V*g/r^2*Z q) at hRate
  rw [hScalar] at hRate
  have hTime := v.backTime_even P hχ hz H O hj hq hv
  change r^2 * (T 0 0 - D*T 0 1) = Y * (angularSliceDeriv v₀ q +
    a*r^2*angularSliceDeriv v.shift q - (a*r^2*(κ+α)-a/2*W)*v.shift q +
    c.gamma/2*g^2*v.lapse q - a/2*D*(k/r^2)*Q q -
    (κ+α-c.gamma/2*f*g)*v₀ q -
    c.gamma/2*(P₀*r*angularSliceDeriv v.scalar q - V*g*radialSliceDeriv v.scalar q)) at hTime
  have hZero : r^2 * T 0 0 = 0 := by
    rw [h01, mul_zero, sub_zero, hRate] at hTime
    linear_combination hTime
  exact (mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ hr)

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
