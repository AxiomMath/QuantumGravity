import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularOperator
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarQuotient

/-! The two quotient derivatives of the angular shape in a fixed frame. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt radial_angular_comm
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterScalarPole_d4_u seedMasterScalarPole_smooth
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarQuotient
open private seedFluxPole_radial_derivative from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPole

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem seedMaster_time_derivative {f : Function4} {u r : ℝ}
    (hf : DifferentiableAt ℝ f (facePastArealPole u r)) :
    d4 f 0 (facePastArealPole u r) = deriv (fun s => f (facePastArealPole s r)) u :=
  seedMasterScalarPole_d4_u (a := (u,r)) hf

private theorem seedMaster_angular_r {S : Function4} {f : QuotientPoint → ℝ} {a : QuotientPoint}
    (hS : DifferentiableAt ℝ S (facePastArealPole a.1 a.2))
    (hf : DifferentiableAt ℝ f a)
    (hEq : ∀ᶠ q in 𝓝 a, S (facePastArealPole q.1 q.2) = 4*q.2^2*f q) :
    d4 S 1 (facePastArealPole a.1 a.2) = 8*a.2*f a + 4*a.2^2*radialSliceDeriv f a := by
  have hNear : Tendsto (fun r => (a.1,r)) (𝓝 a.2) (𝓝 a) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have h : (fun r => S (facePastArealPole a.1 r)) =ᶠ[𝓝 a.2] (fun r => 4*r^2*f (a.1,r)) :=
    hNear.eventually hEq
  rw [seedFluxPole_radial_derivative hS,h.deriv_eq,
    (((hasDerivAt_id' a.2).fun_pow 2).const_mul 4 |>.fun_mul (seedUpper_sliceR hf)).deriv]
  ring

/-- Undo the factor 4r² in the physical mixed angular component.
Only the radial background equation V′ = k enters the wave operator. -/
theorem seedMasterWave_chart {V f : QuotientPoint → ℝ} {u r k : ℝ} {S : Function4}
    (hr : 0 < r) (hV : HasDerivAt (fun s => V (u,s)) k r)
    (hf : ContDiffAt ℝ 2 f (u,r)) (hS : ContDiffAt ℝ 2 S (facePastArealPole u r))
    (hEq : ∀ᶠ q in 𝓝 ((u,r) : QuotientPoint), S (facePastArealPole q.1 q.2) = 4*q.2^2*f q) :
    let p := facePastArealPole u r
    4 * seedMasterWave V f (u,r) =
      2*d4 (d4 S 1) 0 p - 2*d4 S 0 p/r -
      ((V (u,r)/r)*d4 (d4 S 1) 1 p + (k/r-3*V (u,r)/r^2)*d4 S 1 p +
        (4*V (u,r)/r^3-2*k/r^2)*S p) := by
  intro p
  let G (q : QuotientPoint) := q.2*f q
  let g := radialSliceDeriv f
  have hg : ContDiffAt ℝ 1 g (u,r) := radialSliceDeriv_contDiffAt (m := 1) hf
  have hG : ContDiffAt ℝ 2 G (u,r) := contDiffAt_snd.mul hf
  have hu : Tendsto (fun t => (t,r)) (𝓝 u) (𝓝 (u,r)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hR : Tendsto (fun s => (u,s)) (𝓝 r) (𝓝 (u,r)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hPole : Continuous (fun q : QuotientPoint => facePastArealPole q.1 q.2) :=
    seedMasterScalarPole_smooth.continuous
  have hd : DifferentiableAt ℝ (d4 S 1) p :=
    ((hS.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := unit4 1))).differentiableAt_one
  have hNear := hf.eventually (by norm_num)
  have hLift := hPole.continuousAt (x := (u,r)) |>.tendsto.eventually (hS.eventually (by norm_num))
  have hSr : ∀ᶠ q in 𝓝 (u,r),
      d4 S 1 (facePastArealPole q.1 q.2) = 8*q.2*f q + 4*q.2^2*g q := by
    filter_upwards [hNear,hLift,eventually_eventually_nhds.mpr hEq] with q hq hq' hEq'
    exact seedMaster_angular_r (hq'.differentiableAt two_ne_zero)
      (hq.differentiableAt two_ne_zero) hEq'
  have hGr : ∀ᶠ q in 𝓝 (u,r), radialSliceDeriv G q = f q + q.2*g q := by
    filter_upwards [hNear] with q hq
    have h := (hasDerivAt_id' q.2).fun_mul (seedUpper_sliceR (hq.differentiableAt two_ne_zero))
    simpa only [one_mul] using! h.deriv
  have hfU := seedUpper_sliceU (hf.differentiableAt two_ne_zero)
  have hfR := seedUpper_sliceR (hf.differentiableAt two_ne_zero)
  have hgU := seedUpper_sliceU hg.differentiableAt_one
  have hgR := seedUpper_sliceR hg.differentiableAt_one
  have hT : (fun t => S (facePastArealPole t r)) =ᶠ[𝓝 u] (fun t => 4*r^2*f (t,r)) :=
    hu.eventually hEq
  have hTr : (fun t => d4 S 1 (facePastArealPole t r)) =ᶠ[𝓝 u]
      (fun t => 8*r*f (t,r)+4*r^2*g (t,r)) := hu.eventually hSr
  have hRr : (fun s => d4 S 1 (facePastArealPole u s)) =ᶠ[𝓝 r]
      (fun s => 8*s*f (u,s)+4*s^2*g (u,s)) := hR.eventually hSr
  have hGt : (fun t => radialSliceDeriv G (t,r)) =ᶠ[𝓝 u]
      (fun t => f (t,r) + r*g (t,r)) := hu.eventually hGr
  have hMix : angularSliceDeriv (radialSliceDeriv G) (u,r) =
      angularSliceDeriv f (u,r) + r*angularSliceDeriv g (u,r) :=
    hGt.deriv_eq.trans (hfU.add (hgU.const_mul r)).deriv
  have hFlux : radialSliceDeriv (fun q => q.2 * V q * g q) (u,r) =
      (V (u,r) + r*k)*g (u,r) + r*V (u,r)*radialSliceDeriv g (u,r) := by
    simpa only [one_mul] using! (((hasDerivAt_id' r).fun_mul hV).fun_mul hgR).deriv
  have hRs := (((hasDerivAt_id' r).const_mul 8).fun_mul hfR).fun_add
    ((((hasDerivAt_id' r).fun_pow 2).const_mul 4).fun_mul hgR)
  change 4 * (2*r*radialSliceDeriv (angularSliceDeriv G) (u,r) -
    radialSliceDeriv (fun q => q.2 * V q * g q) (u,r)) = _
  dsimp only [p] at hd ⊢
  rw [radial_angular_comm hG,hMix,hFlux,seedMaster_time_derivative hd,hTr.deriv_eq,
    ((hfU.const_mul (8*r)).fun_add (hgU.const_mul (4*r^2))).deriv,
    seedMaster_time_derivative (hS.differentiableAt two_ne_zero),hT.deriv_eq,
    (hfU.const_mul (4*r^2)).deriv,seedFluxPole_radial_derivative hd,hRr.deriv_eq,hRs.deriv,
    hSr.self_of_nhds,hEq.self_of_nhds]
  dsimp only [g]
  field_simp [hr.ne']
  ring

end QG.Scalar.Laboratory
