import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
import QG.Scalar.Measurements.NullFaces.Charts.FacePolarGaugeEquations

/-! The two high polar pure-gauge equations on the actual signed background. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG monopoleD monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB
  seedHighPolarB₁ seedHighPolarJ from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarB₁_eq hasDerivAt_polarBlock from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private def seedHighPolarK (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : ℝ × ℝ) : Block2 :=
  let m := E.fields.k p/p.2^2
  let Dr := radialSliceDeriv (monopoleD E) p
  let f := radialSliceDeriv E.fields.φ
  let μ := radialSliceDeriv f p+f p/p.2
  let P₀ := 2*monopoleG E p-E.fields.V p*f p
  !![(a-2)*m-Dr/p.2,0;
    c.gamma*E.fields.k p*polarA c a*f p/p.2,-Dr/p.2-a*m+c.gamma*P₀*μ/2]

private def seedHighPolarN (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : ℝ × ℝ) : Block2 :=
  let m := E.fields.k p/p.2^2
  let ν := c.gamma*E.fields.k p/(a*p.2^4)
  let f := radialSliceDeriv E.fields.φ
  let μ := radialSliceDeriv f p+f p/p.2
  !![-ν*polarA c a*p.2,0;-c.gamma*m*f p/2,-c.gamma*μ/2]

private def seedHighPolarE (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : ℝ × ℝ) : Block2 :=
  let ν := c.gamma*E.fields.k p/(a*p.2^4)
  !![ν*polarA c a*p.2,0;0,-c.gamma*radialSliceDeriv E.fields.φ p/(2*p.2)]

private def seedHighPolarF₀ (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : ℝ × ℝ) : Block2 :=
  !![-(c.gamma*E.fields.k p/(a*p.2^4)),0;0,0]

/-- The pure gauge orbit satisfies both reduced coefficient equations
at every positive point of the original signed chart. In particular,
the partials here differentiate the actual `B₁`, `J` and `S`
on both sides of the neighboring leaf. -/
theorem SeedDiamondRawInputs.highPolar_reducedGauge
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param} (hχ : Completion χ)
    (hz : Seed c χ θ z) {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2)
    {a : ℝ} (ha : 2 ≤ a) :
    let r := p.2
    let B := seedHighPolarB E a p
    let B₁ := seedHighPolarB₁ E a p
    let B₁r := deriv (fun s => seedHighPolarB₁ E a (p.1,s)) r
    let B₁u := deriv (fun t => seedHighPolarB₁ E a (t,r)) p.1
    let J := seedHighPolarJ E p
    let Ju := deriv (fun t => seedHighPolarJ E (t,r)) p.1
    let M := seedHighPolarM E a p
    let D := monopoleD E p
    let Dr := radialSliceDeriv (monopoleD E) p
    let D₁ := seedHighPolarD₁ E p
    let K := seedHighPolarK E a p
    let N := seedHighPolarN E a p
    let E₁ := seedHighPolarE E a p
    let F₀ := seedHighPolarF₀ E a p
    let S := seedHighPolarS E a p
    let Sr := deriv (fun s => seedHighPolarS E a (p.1,s)) r
    B₁u+B₁u = Dr • B₁+D • (B₁r+B₁*J)+K*B+N*M+B₁*S+B₁*S ∧
      Sr = D₁*B₁+E₁*B+F₀*M-Ju-S*J+J*S := by
  intro r B B₁ B₁r B₁u J Ju M D Dr D₁ K N E₁ F₀ S Sr
  let m (q : ℝ × ℝ) := E.fields.k q/q.2^2
  let F := radialSliceDeriv E.fields.φ
  have hΓ := QG.Geometry.gamma_pos c
  have hA : (polarA c a)^2 = a*(a-2)/c.gamma :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ha)) hΓ.le)
  obtain ⟨hDr,hMr,hMu⟩ := E.highPolar_coefficient_derivatives hχ hz hp hr
  have hDr' := hDr.deriv
  have hMr' := hMr.deriv
  have hMu' := hMu.deriv
  change radialSliceDeriv (monopoleD E) p = _ at hDr'
  change radialSliceDeriv m p = _ at hMr'
  change angularSliceDeriv m p = _ at hMu'
  obtain ⟨hGr,hFu,hGrr,hFur,hGru,_⟩ := E.highPolar_backgroundJets hχ hz hp hr
  have hVu := E.temporalConstraint hχ hz hp hr
  have hVu' : angularSliceDeriv E.fields.V p =
      angularSliceDeriv E.fields.k p/E.fields.k p*E.fields.V p+
        c.gamma/2*monopoleG E p*(monopoleG E p-E.fields.V p*F p) := by
    change angularSliceDeriv E.fields.V p - _ =
      c.gamma/2*monopoleG E p*(monopoleG E p-E.fields.V p*F p) at hVu
    linarith
  have hJu := (hasDerivAt_polarBlock (hasDerivAt_const p.1 (0 : ℝ)) hMu
    (hasDerivAt_const p.1 (0 : ℝ)) (hasDerivAt_const p.1 (0 : ℝ))).deriv
  have hB₁r : B₁r = _ := (E.highPolar_B₁_derivatives a hp hr).1.deriv
  have hB₁u : B₁u = _ := (E.highPolar_B₁_derivatives a hp hr).2.deriv
  have hSr : Sr = _ := (E.highPolar_shift_derivative hχ hz hp hr a).deriv
  change Ju = _ at hJu
  rw [hB₁r,hB₁u,hSr,hJu]
  dsimp only [B₁,B,J,M,D,Dr,D₁,K,N,E₁,F₀,S,r]
  dsimp only [m] at hMr' hMu'
  rw [seedHighPolarB₁_eq E a hp]
  dsimp only [seedHighPolarB,seedHighPolarJ,seedHighPolarM,seedHighPolarD₁,seedHighPolarK,
    seedHighPolarN,seedHighPolarE,seedHighPolarF₀,seedHighPolarS,seedHighPolarX,seedHighPolarY,
    seedHighPolarW,polarColumns,polarEntries]
  rw [hGru,hGrr,hFur,hFu,hGr,hDr',hMr',hMu',hVu']
  exact facePolar_pureGauge_coefficients hΓ.ne' (by linarith) hr.ne'
    (E.fields.k_pos p hp).ne' hA

end QG.Scalar.Laboratory
