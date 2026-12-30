import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart

/-! The velocity of the odd master field at an equatorial point of the optical chart. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero stationWaveTime_succ
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- At the reflection slice the areal radius has zero time derivative.
The two first-order Bondi identities then give the radial shear derivative
with precisely the same coefficient as the mixed slot. -/
theorem stationChange_velocity {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    {p : QuotientPoint} {Q : QuotientPoint → QuotientPoint} {ρ a t : ℝ}
    {X U : QuotientPoint → ℝ} (h : Q p ∈ D.patch) (hQ : DifferentiableAt ℝ Q p)
    (hs : fderiv ℝ Q p (1,0) = (-ρ,0))
    (hr : fderiv ℝ Q p (0,1) = (-ρ,ρ * (D.V (Q p) / (Q p).2)))
    (hX : DifferentiableAt ℝ X (Q p)) (hU : ContDiffAt ℝ 3 U (Q p))
    (hR : radialSliceDeriv (seedMasterOddQ D U) (Q p) =
      (a-2) * (Q p).2^2 * radialSliceDeriv X (Q p))
    (hA : seedMasterOddDefect D a X U (Q p) = 0) :
    stationWaveTime (fun y => t * seedMasterOddQ D U (Q y) / (Q y).2) 1 p =
      t * (a-2) * (Q p).2 * (ρ * U (Q p) - fderiv ℝ X (Q p) (fderiv ℝ Q p (0,1))) := by
  let q := Q p
  let M := seedMasterOddQ D U
  let d := D.V q / q.2
  have hM : DifferentiableAt ℝ M q :=
    (seedMasterOddQ_contDiffAt D h hU).differentiableAt (by decide)
  have hTime : HasDerivAt (fun s => Q (s,p.2)) (-ρ,0) p.1 := by
    rw [← hs]
    exact hQ.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hM' := hM.hasFDerivAt.comp_hasDerivAt p.1 hTime
  have hF : HasDerivAt (fun s => t * M (Q (s,p.2)) / (Q (s,p.2)).2)
      ((t * fderiv ℝ M q (-ρ,0) * q.2 - t * M q * 0) / q.2^2) p.1 :=
    (hM'.const_mul t).div hTime.snd (D.chart.2.2.2 _ h).2.1.ne'
  have hu : fderiv ℝ M q (-ρ,0) = -ρ * angularSliceDeriv M q := by
    rw [show ((-ρ,0) : QuotientPoint) = -ρ • ((1,0) : QuotientPoint) by
      ext <;> simp, map_smul, smul_eq_mul, angularSliceDeriv_eq hM]
  have hx : fderiv ℝ X q (-ρ,ρ * d) =
      -ρ * angularSliceDeriv X q + ρ*d * radialSliceDeriv X q := by
    rw [show ((-ρ,ρ*d) : QuotientPoint) =
        -ρ • ((1,0) : QuotientPoint) + (ρ*d) • ((0,1) : QuotientPoint) by
      ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      angularSliceDeriv_eq hX, radialSliceDeriv_eq hX]
  change angularSliceDeriv M q - d * radialSliceDeriv M q +
    (a-2) * q.2^2 * (U q + angularSliceDeriv X q) = 0 at hA
  change radialSliceDeriv M q = (a-2) * q.2^2 * radialSliceDeriv X q at hR
  rw [hR] at hA
  rw [stationWaveTime_succ, stationWaveTime_zero, hr]
  change deriv (fun s => t * M (Q (s,p.2)) / (Q (s,p.2)).2) p.1 =
    t * (a-2) * q.2 * (ρ * U q - fderiv ℝ X q (-ρ,ρ*d))
  rw [hF.deriv, hu, hx]
  have hq : 0 < q.2 := (D.chart.2.2.2 _ h).2.1
  field_simp
  linear_combination -t * ρ * q.2 * hA

end QG.Scalar.Measurements.Stations
