import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets

/-! Mixed derivative of the original high polar gauge frame. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarB seedHighPolarJ seedHighPolarB₁
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private hasDerivAt_polarBlock from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private def seedHighPolarBu (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : ℝ × ℝ) : Block2 :=
  deriv (fun t => seedHighPolarB E a (t,p.2)) p.1

private theorem seedHighPolarBu_eq (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) :
    let Fu := angularSliceDeriv (radialSliceDeriv E.fields.φ)
    let Gu := angularSliceDeriv (monopoleG E)
    seedHighPolarBu E a p = !![0,0;a*p.2^2*Fu p/2,Gu p] := by
  intro Fu Gu
  let O := E.U ×ˢ E.S
  have hO : IsOpen O := E.open_u.prod E.open_s
  have hN := hO.mem_nhds hp
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hO E.fields.smooth.2.2
  have hFu := seedUpper_sliceU ((hF.contDiffAt hN).differentiableAt (by simp))
  have hGu := seedUpper_sliceU (((contDiffOn_snd.mul hU).contDiffAt hN).differentiableAt (by simp))
  have hYu := (hFu.const_mul (a*p.2^2)).div_const 2
  exact (hasDerivAt_polarBlock (hasDerivAt_const p.1 (polarA c a*p.2))
    (hasDerivAt_const p.1 (0 : ℝ)) hYu hGu).deriv

private theorem seedHighPolarBu_hasDerivAt (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) :
    let r := p.2
    let F := radialSliceDeriv E.fields.φ
    let Fu := angularSliceDeriv F
    let Gr := radialSliceDeriv (monopoleG E)
    HasDerivAt (fun s => seedHighPolarBu E a (p.1,s))
      !![0,0;a*r*Fu p+a*r^2*radialSliceDeriv Fu p/2,angularSliceDeriv Gr p] r := by
  intro r F Fu Gr
  let O := E.U ×ˢ E.S
  have hO : IsOpen O := E.open_u.prod E.open_s
  have hN := hO.mem_nhds hp
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hO E.fields.smooth.2.2
  have hG := contDiffOn_snd.mul hU
  have hGu := (seedUpper_sliceSmooth hO hG).1
  have hFu := (seedUpper_sliceSmooth hO hF).1
  have hFur := seedUpper_sliceR ((hFu.contDiffAt hN).differentiableAt (by simp))
  have hGur := (seedUpper_sliceR ((hGu.contDiffAt hN).differentiableAt (by simp))).congr_deriv
    (seedSlice_mixed ((hG.contDiffAt hN).of_le (by simp)))
  have hYur : HasDerivAt (fun s => a*s^2*Fu (p.1,s)/2)
      (a*r*Fu p+a*r^2*radialSliceDeriv Fu p/2) r := by
    refine ((((hasDerivAt_id' r).pow 2).const_mul a).fun_mul hFur |>.div_const 2).congr_deriv ?_
    change (a*(2*r^1*1)*Fu p+a*r^2*radialSliceDeriv Fu p)/2 = _
    ring
  have hR : ∀ᶠ s in 𝓝 r, (p.1,s) ∈ O :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hN
  exact (hasDerivAt_polarBlock (hasDerivAt_const r (0 : ℝ)) (hasDerivAt_const r (0 : ℝ))
    hYur hGur).congr_of_eventuallyEq (hR.mono fun s hs => seedHighPolarBu_eq E a hs)

/-- On the original signed chart, differentiating `B₁=B_r+BJ`
in time gives the radial derivative of `B_u` together with the
two differentiated connection terms. -/
theorem SeedDiamondRawInputs.highPolar_mixedGauge (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    let r := p.2
    let B := seedHighPolarB E a p
    let J := seedHighPolarJ E p
    let Ju := deriv (fun t => seedHighPolarJ E (t,r)) p.1
    let Bu := seedHighPolarBu E a p
    let Bur := deriv (fun s => seedHighPolarBu E a (p.1,s)) r
    let B₁u := deriv (fun t => seedHighPolarB₁ E a (t,r)) p.1
    B₁u = Bur+Bu*J+B*Ju := by
  intro r B J Ju Bu Bur B₁u
  let m (q : ℝ × ℝ) := E.fields.k q/q.2^2
  have hk := E.fields.smooth.1.contDiffAt ((E.open_u.prod E.open_s).mem_nhds hp)
  have hk' := seedUpper_sliceU (hk.differentiableAt (by simp))
  have hm := (hk'.div_const (r^2))
  have hJu := (hasDerivAt_polarBlock (hasDerivAt_const p.1 (0 : ℝ)) hm
    (hasDerivAt_const p.1 (0 : ℝ)) (hasDerivAt_const p.1 (0 : ℝ))).deriv
  have hMu : angularSliceDeriv m p = angularSliceDeriv E.fields.k p/r^2 := hm.deriv
  have hB₁u : B₁u = _ := (E.highPolar_B₁_derivatives a hp hr).2.deriv
  have hBur : Bur = _ := (seedHighPolarBu_hasDerivAt E a hp).deriv
  change Ju = _ at hJu
  rw [hB₁u,hBur,hJu]
  dsimp only [Bu,B,J,r]
  dsimp only [r,m] at hMu
  rw [seedHighPolarBu_eq E a hp,hMu]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedHighPolarB,seedHighPolarJ,polarColumns,Matrix.mul_apply,
      Matrix.add_apply,Fin.sum_univ_two] <;> ring

end QG.Scalar.Laboratory
