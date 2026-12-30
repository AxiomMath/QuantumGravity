import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficients
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMasterRadial
import QG.Scalar.Measurements.NullFaces.Charts.FacePolarTemporalCancellation

/-! The temporal cancellation written in the actual differentiated matrices. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB seedHighPolarB₁
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private hasDerivAt_polarBlock seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarBu seedHighPolarBu_eq from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The original time derivative of the momentum matrix, expanded in the
time derivatives of its scalar entries, for comparison with the existing
temporal cancellation. -/
private theorem seedMaster_momentum_angular_formula (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ) {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) :
    let r := p.2
    let v := E.fields.V p
    let F := radialSliceDeriv E.fields.φ
    let G := monopoleG E
    let Y := seedHighPolarY E a p
    let Yu := a*r^2*angularSliceDeriv F p/2
    let Wu := a/c.gamma*((a+1)*r*angularSliceDeriv E.fields.k p-3*angularSliceDeriv E.fields.V p) +
      a/4*r^2*(angularSliceDeriv E.fields.V p*(F p)^2 + 2*v*F p*angularSliceDeriv F p)
    angularSliceDeriv (seedHighPolarM E a) p =
      !![2*Y*Yu,Wu;2*(Yu*G p+Y*angularSliceDeriv G p)-Wu,2*G p*angularSliceDeriv G p] := by
  intro r v F G Y Yu Wu
  have hO := E.open_u.prod E.open_s
  have hNear := hO.mem_nhds hp
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hO E.fields.smooth.2.2
  have hF := seedUpper_sliceU ((hφr.contDiffAt hNear).differentiableAt (by simp))
  have hG := seedUpper_sliceU (((contDiffOn_snd.mul hφu).contDiffAt hNear).differentiableAt (by simp))
  have hK := seedUpper_sliceU ((E.fields.smooth.1.contDiffAt hNear).differentiableAt (by simp))
  have hV := seedUpper_sliceU ((E.fields.smooth.2.1.contDiffAt hNear).differentiableAt (by simp))
  have hX : HasDerivAt (fun t => seedHighPolarX E a (t,r)) 0 p.1 :=
    hasDerivAt_const p.1 (polarA c a*r)
  have hY : HasDerivAt (fun t => seedHighPolarY E a (t,r)) Yu p.1 :=
    (hF.const_mul (a*r^2)).div_const 2
  have hW : HasDerivAt (fun t => seedHighPolarW E a (t,r)) Wu p.1 := by
    have hLinear := ((hK.const_mul ((a+1)*r)).sub (hV.const_mul 3)).const_mul (a/c.gamma)
    have hSquares := (((hV.const_mul (a/4)).fun_mul (hasDerivAt_const p.1 (r^2))).fun_mul
      (hF.fun_pow 2))
    apply (hLinear.add hSquares).congr_deriv
    dsimp only [Wu,v,F]
    ring
  have h₀₀ := ((hX.fun_pow 2).add (hY.fun_pow 2)).congr_deriv (show _ = 2*Y*Yu by
    change 2*(seedHighPolarX E a p)^1*0+2*(seedHighPolarY E a p)^1*Yu = 2*Y*Yu
    simp [Y])
  have h₁₀ := (((hY.const_mul 2).fun_mul hG).fun_sub hW).congr_deriv
    (show _ = 2*(Yu*G p+Y*angularSliceDeriv G p)-Wu by
      change 2*Yu*G p+(2*Y)*angularSliceDeriv G p-Wu = _
      ring)
  have h₁₁ := (hG.fun_pow 2).congr_deriv (show _ = 2*G p*angularSliceDeriv G p by
    change 2*(G p)^1*angularSliceDeriv G p = 2*G p*angularSliceDeriv G p
    rw [pow_one])
  exact (hasDerivAt_polarBlock h₀₀ hW h₁₀ h₁₁).deriv

/-- The temporal cancellation in the form consumed by the reconstructed
radial constraint, with both occurrences of its propagation speed (D/2). -/
theorem SeedDiamondRawInputs.seedMaster_temporal_matrix
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) (a : ℝ) :
    let M := seedHighPolarM E a p
    let Mu := angularSliceDeriv (seedHighPolarM E a) p
    let B := seedHighPolarB E a p
    let Bu := angularSliceDeriv (seedHighPolarB E a) p
    let B₁ := seedHighPolarB₁ E a p
    let S := seedHighPolarS E a p
    let D₁ := seedHighPolarD₁ E p
    let d := monopoleD E p/2
    let G₁ := (D₁*B-S)ᵀ
    let C₀ := M*D₁-(Buᵀ+Buᵀ)+d • (B₁ᵀ+B₁ᵀ)
    C₀*B+Mu-M*S-d • (Bᵀ*B₁+Bᵀ*B₁) = G₁*Mᵀ := by
  intro M Mu B Bu B₁ S D₁ d G₁ C₀
  let F := radialSliceDeriv E.fields.φ
  let Φu := angularSliceDeriv E.fields.φ
  let G := monopoleG E
  have hO := E.open_u.prod E.open_s
  have hNear := hO.mem_nhds hp
  have hφu := (seedUpper_sliceSmooth hO E.fields.smooth.2.2).1
  have hSmooth := (hφu.contDiffAt hNear).differentiableAt (by simp)
  have hGu : angularSliceDeriv G p = p.2*angularSliceDeriv Φu p :=
    ((seedUpper_sliceU hSmooth).const_mul p.2).deriv
  have hGr : radialSliceDeriv G p = Φu p+p.2*radialSliceDeriv Φu p := by
    change deriv (fun s => s*Φu (p.1,s)) p.2 = _
    simpa only [one_mul] using (((hasDerivAt_id' p.2).fun_mul (seedUpper_sliceR hSmooth)).deriv)
  have hk := (E.fields.k_pos p hp).ne'
  have hKr : radialSliceDeriv E.fields.k p = c.gamma/4*p.2*E.fields.k p*(F p)^2 :=
    (E.radialConstraint hχ hz hp hr).deriv
  have hKRatio : p.2*radialSliceDeriv E.fields.k p/E.fields.k p = c.gamma*p.2^2*(F p)^2/4 := by
    rw [hKr]
    field_simp [hk]
  have hScale (Q : Block2) : d • (Q+Q) = monopoleD E p • Q := by
    rw [← two_smul ℝ Q,smul_smul]
    dsimp only [d]
    rw [div_mul_cancel₀ _ two_ne_zero]
  have hTheory := E.highPolar_temporal_cancellation hχ hz hp hr a
  dsimp only at hTheory
  rw [← hGu,← hGr,hKRatio] at hTheory
  dsimp only [C₀]
  rw [hScale,hScale,← two_smul ℝ Buᵀ]
  dsimp only [Bu,Mu,B₁]
  rw [show angularSliceDeriv (seedHighPolarB E a) p = seedHighPolarBu E a p from rfl,
    seedHighPolarBu_eq E a hp,seedHighPolarB₁_eq E a hp,seedMaster_momentum_angular_formula E a hp]
  exact hTheory

end QG.Scalar.Laboratory
