import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
import QG.Scalar.Measurements.NullFaces.Charts.FacePolarMasterRadialRead

/-! The radial high polar master cancellation on the signed areal background. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarB seedHighPolarB₁
  seedHighPolarJ seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private hasDerivAt_polarBlock seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarK seedHighPolarN seedHighPolarE seedHighPolarF₀
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedHighPolarBu seedHighPolarBu_hasDerivAt from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The exact high polar `C₁` of Volume III, `sp:III:char-reduceC`,
on each neighboring leaf of the original signed chart. -/
def seedHighPolarC₁ (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : ℝ × ℝ) : Block2 :=
  let B := seedHighPolarB E a p
  let Bu := seedHighPolarBu E a p
  let G₁ := (seedHighPolarD₁ E p*B-seedHighPolarS E a p)ᵀ
  seedHighPolarM E a p*seedHighPolarD₁ E p-Buᵀ-Buᵀ+monopoleD E p • (seedHighPolarB₁ E a p)ᵀ-
    G₁*Bᵀ-G₁*Bᵀ

/-- The actual high polar coefficient satisfies
`C₁′ + Jᵀ C₁ = M E − Bᵀ K` at each positive point of the
signed areal chart, with the original angular normalization. -/
theorem SeedDiamondRawInputs.highPolar_C₁_derivative
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : ℝ × ℝ}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) {a : ℝ} (ha : 2 ≤ a) :
    let B := seedHighPolarB E a p
    let J := seedHighPolarJ E p
    let M := seedHighPolarM E a p
    let K := seedHighPolarK E a p
    let E₁ := seedHighPolarE E a p
    HasDerivAt (fun s => seedHighPolarC₁ E a (p.1,s))
      (M*E₁-Bᵀ*K-Jᵀ*seedHighPolarC₁ E a p) p.2 := by
  intro B J M K E₁
  let r := p.2
  let F := radialSliceDeriv E.fields.φ
  let D₁r : Block2 := !![0,0;0,c.gamma*radialSliceDeriv F p/2]
  let B₁ := seedHighPolarB₁ E a p
  let F₀ := seedHighPolarF₀ E a p
  let N := seedHighPolarN E a p
  let Dr := radialSliceDeriv (monopoleD E) p
  have ha₀ : a ≠ 0 := by linarith
  have hF := (seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2).2
  have hFr := seedUpper_sliceR
    ((hF.contDiffAt ((E.open_u.prod E.open_s).mem_nhds hp)).differentiableAt (by simp))
  have hD₁ : HasDerivAt (fun s => seedHighPolarD₁ E (p.1,s)) D₁r r :=
    hasDerivAt_polarBlock (hasDerivAt_const r _) (hasDerivAt_const r _)
      (hasDerivAt_const r _) ((hFr.const_mul c.gamma).div_const 2)
  have hDr : HasDerivAt (fun s => monopoleD E (p.1,s)) Dr r :=
    seedUpper_sliceR (((E.fields.smooth.2.1.contDiffAt ((E.open_u.prod E.open_s).mem_nhds hp)).div
      contDiffAt_snd hr.ne').differentiableAt (by simp))
  have hB := (E.highPolar_columns_derivative a hp).differentiableAt.hasDerivAt
  have hBr : deriv (fun s => seedHighPolarB E a (p.1,s)) r = B₁-B*J := by
    change _ = _ + B*J - B*J
    abel
  have hBu := (seedHighPolarBu_hasDerivAt E a hp).differentiableAt.hasDerivAt
  have hB₁ := (E.highPolar_B₁_derivatives a hp hr).1.differentiableAt.hasDerivAt
  have hS := (E.highPolar_shift_derivative hχ hz hp hr a).differentiableAt.hasDerivAt
  have hM := E.highPolar_momentum_derivative hχ hz hp hr ha
  change HasDerivAt (fun s => seedHighPolarM E a (p.1,s)) ((2 : ℝ) • (Bᵀ*B₁)-Jᵀ*M-M*J) r at hM
  have hMr : (2 : ℝ) • (Bᵀ*B₁)-Jᵀ*M-M*J = Bᵀ*B₁+Bᵀ*B₁-Jᵀ*M-M*J := by
    rw [two_smul]
  have hMs : M+Mᵀ = Bᵀ*B+Bᵀ*B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,B,seedHighPolarM,seedHighPolarB,polarEntries,polarColumns,
        Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hCoe :
      let E₀ := D₁r-J*seedHighPolarD₁ E p-E₁
      let Q := K+B₁*seedHighPolarD₁ E p+B₁*seedHighPolarD₁ E p+B*E₀+B*E₀
      F₀*Bᵀ+F₀*Bᵀ = Nᵀ+E₀ ∧ Qᵀ = Q ∧ F₀ᵀ = F₀ := by
    dsimp only [B₁]
    rw [seedHighPolarB₁_eq E a hp]
    exact facePolar_radial_coefficients ha₀ hr.ne'
  obtain ⟨hN,hQ,hF₀⟩ := hCoe
  obtain ⟨hWave,hConstraint⟩ := E.highPolar_reducedGauge hχ hz hp hr ha
  exact facePolar_radial_C₁_read hDr hB hBu hB₁ hM hD₁ hS hBr
    (E.highPolar_mixedGauge a hp hr) hWave hConstraint hMs hMr hF₀ hN hQ

end QG.Scalar.Laboratory
