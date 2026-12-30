import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets

/-! Lapse, propagation and angular constraint coefficients on the actual chart. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG monopoleS monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private hasDerivAt_polarBlock from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private def seedHighPolarD₁ (E : SeedDiamondRawInputs e z τ b) (p : ℝ × ℝ) : Block2 :=
  !![0,0;0,c.gamma*radialSliceDeriv E.fields.φ p/2]

private def seedHighPolarS (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : ℝ × ℝ) : Block2 :=
  let m := E.fields.k p/p.2^2
  let f := radialSliceDeriv E.fields.φ p
  !![-m*a*p.2/2,-m*monopoleD E p;
    a*(1+c.gamma*p.2^2*f^2/4)/2,monopoleS E p+a*p.2*m/2]

/-- Exact derivatives of the positive-radius propagation coefficient
and connection density on the original signed chart. -/
theorem SeedDiamondRawInputs.highPolar_coefficient_derivatives
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : ℝ × ℝ}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    let r := p.2
    let k := E.fields.k
    let m (q : ℝ × ℝ) := k q/q.2^2
    let F := radialSliceDeriv E.fields.φ
    let kr := c.gamma/4*r*k p*(F p)^2
    let D := monopoleD E
    HasDerivAt (fun s => D (p.1,s)) ((k p-D p)/r) r ∧
    HasDerivAt (fun s => m (p.1,s)) (kr/r^2-2*k p/r^3) r ∧
    HasDerivAt (fun t => m (t,r)) (angularSliceDeriv k p/r^2) p.1 := by
  intro r k m F kr D
  have hr₀ : r ≠ 0 := hr.ne'
  have hO := E.open_u.prod E.open_s
  have hkU := seedUpper_sliceU ((E.fields.smooth.1.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
  have hkr : HasDerivAt (fun s => k (p.1,s)) kr r := E.radialConstraint hχ hz hp hr
  have hVr := E.fields.radialEinstein p hp hr
  refine ⟨?_,?_,hkU.div_const (r^2)⟩
  · refine (hVr.div (hasDerivAt_id' r) hr₀).congr_deriv ?_
    change (k p*r-E.fields.V p*1)/r^2 = _
    dsimp only [D,monopoleD]
    field_simp [hr₀]
    ring
  · refine (hkr.div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr₀)).congr_deriv ?_
    change (kr*r^2-k p*(2*r^1*1))/(r^2)^2 = _
    field_simp [hr₀]

/-- The derivative of the high polar shift matrix. The radial Einstein
constraint has already rewritten `r k_r/k` as `γ r² φ_r²/4`
in its lower left entry. -/
theorem SeedDiamondRawInputs.highPolar_shift_derivative
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : ℝ × ℝ}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) (a : ℝ) :
    let r := p.2
    let k := E.fields.k
    let m := k p/r^2
    let D := monopoleD E p
    let Dr := (k p-D)/r
    let F := radialSliceDeriv E.fields.φ
    let fr := radialSliceDeriv F p
    let fu := angularSliceDeriv F p
    let kr := c.gamma/4*r*k p*(F p)^2
    let mr := kr/r^2-2*k p/r^3
    HasDerivAt (fun s => seedHighPolarS E a (p.1,s))
      !![-a*(mr*r+m)/2,-(mr*D+m*Dr);
        a*c.gamma/4*(r*(F p)^2+r^2*F p*fr),c.gamma/2*r*F p*fu+a*(m+r*mr)/2] r := by
  intro r k m D Dr F fr fu kr mr
  let m₀ (q : ℝ × ℝ) := k q/q.2^2
  obtain ⟨hD,hm,_⟩ := E.highPolar_coefficient_derivatives hχ hz hp hr
  have hd : HasDerivAt (fun s => monopoleD E (p.1,s)) Dr r := hD
  have hmd : HasDerivAt (fun s => m₀ (p.1,s)) mr r := hm
  have hO := E.open_u.prod E.open_s
  have hF := (seedUpper_sliceSmooth hO E.fields.smooth.2.2).2
  have hFr := seedUpper_sliceR ((hF.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
  have hS := (E.highPolar_backgroundJets hχ hz hp hr).2.2.2.2.2
  have hSlope : HasDerivAt (fun s => monopoleS E (p.1,s)) (c.gamma/2*r*F p*fu) r := by
    apply (seedUpper_sliceR ?_).congr_deriv
    · exact hS
    · have hSmooth := (seedUpper_sliceSmooth hO E.fields.smooth.1).1.div E.fields.smooth.1
        (fun q hq => (E.fields.k_pos q hq).ne')
      exact (hSmooth.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have h₀₀ : HasDerivAt (fun s => -(m₀ (p.1,s))*a*s/2) (-a*(mr*r+m)/2) r := by
    apply (((hmd.neg.mul_const a).mul (hasDerivAt_id' r)).div_const 2).congr_deriv
    change (-mr*a*r + -m*a*1)/2 = _
    ring
  have h₀₁ := (hmd.mul hd).neg
  have h₁₀ : HasDerivAt (fun s => a*(1+c.gamma*s^2*(F (p.1,s))^2/4)/2)
      (a*c.gamma/4*(r*(F p)^2+r^2*F p*fr)) r := by
    apply (((((hasDerivAt_id' r).pow 2).const_mul c.gamma).mul
      (hFr.fun_pow 2) |>.div_const 4 |>.const_add 1 |>.const_mul a).div_const 2).congr_deriv
    change a*((c.gamma*(2*r^1*1)*(F p)^2+c.gamma*r^2*(2*(F p)^1*fr))/4)/2 = _
    ring
  have h₁₁ : HasDerivAt (fun s => monopoleS E (p.1,s)+a*s*m₀ (p.1,s)/2)
      (c.gamma/2*r*F p*fu+a*(m+r*mr)/2) r := by
    apply (hSlope.add ((((hasDerivAt_id' r).const_mul a).mul hmd).div_const 2)).congr_deriv
    change c.gamma/2*r*F p*fu + (a*1*m+a*r*mr)/2 = _
    ring
  have h₀₁' : HasDerivAt (fun s => -m₀ (p.1,s)*monopoleD E (p.1,s))
      (-(mr*D+m*Dr)) r :=
    h₀₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => neg_mul _ _)
  exact hasDerivAt_polarBlock h₀₀ h₀₁' h₁₀ h₁₁

end QG.Scalar.Laboratory
