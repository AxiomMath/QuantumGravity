import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReduced

/-! Components of the even reduced evolution and radial transport system. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarD₁ from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarK seedHighPolarN seedHighPolarE seedHighPolarF₀
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMasterReduced_pair_radial seedMasterReduced_pair_mixed seedMasterReduced_pair_principal
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReduced
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints
open private seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- Resolve the two wave, two radial constraint, and two momentum equations
into their scalar components on the original signed patch. -/
theorem seedMasterBackEven_rows (P : SeedDiamondRawInputs e z τ b)
    {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2) (a : ℝ)
    {H n R₀ : QuotientPoint → Duo}
    (hH : ContDiffAt ℝ 2 H p) (hn : DifferentiableAt ℝ n p) (hR : DifferentiableAt ℝ R₀ p)
    (hRows : seedMasterReducedAt P a H n R₀ p) :
    let r := p.2
    let A := polarA c a
    let k := P.fields.k p
    let F := radialSliceDeriv P.fields.φ
    let μ := radialSliceDeriv F p + F p/r
    let m := k/r^2
    let ν := c.gamma*k/(a*r^4)
    let X := fun q => H q 0
    let Z := fun q => H q 1
    let U := fun q => -R₀ q 0
    let ℓ := fun q => R₀ q 1
    let D := monopoleD P
    (2*radialSliceDeriv (angularSliceDeriv X) p =
      radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p +
        ((a-2)*m-radialSliceDeriv D p/r)*X p + (-ν*A*r)*n p 0 +
          2*(A*(-U p)+(m*(A*r))*ℓ p)) ∧
    (2*radialSliceDeriv (angularSliceDeriv Z) p =
      radialSliceDeriv (fun q => D q*radialSliceDeriv Z q) p +
        (c.gamma*k*A*F p/r*X p+
          (-radialSliceDeriv D p/r-a*m+c.gamma*seedMasterReducedP₀ P p*μ/2)*Z p) +
        (-c.gamma*m*F p/2*n p 0+ -c.gamma*μ/2*n p 1) +
        2*((a*r*F p+a*r^2*radialSliceDeriv F p/2)*(-U p) +
          (radialSliceDeriv (monopoleG P) p+m*(a*r^2*F p/2))*ℓ p)) ∧
    radialSliceDeriv U p = ν*(n p 0-A*r*X p)-m*ℓ p ∧
    radialSliceDeriv ℓ p = c.gamma/2*F p*(radialSliceDeriv Z p-Z p/r) ∧
    radialSliceDeriv (fun q => n q 0) p =
      2*(A*r*radialSliceDeriv X p+a*r^2*F p/2*radialSliceDeriv Z p) ∧
    radialSliceDeriv (fun q => n q 1) p = 2*monopoleG P p*radialSliceDeriv Z p-m*n p 0 := by
  intro r A k F μ m ν X Z U ℓ D
  have hX : ContDiffAt ℝ 2 X p := contDiffAt_pi.mp hH 0
  have hZ : ContDiffAt ℝ 2 Z p := contDiffAt_pi.mp hH 1
  have hd : DifferentiableAt ℝ D p := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.V q / q.2) p
    have hV : DifferentiableAt ℝ P.fields.V p :=
      (P.fields.smooth.2.1.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp)).differentiableAt
        (by simp)
    simp_rw [div_eq_mul_inv]
    exact hV.mul (differentiableAt_snd.inv hr.ne')
  have hHd : H = fun q => ![X q,Z q] := by
    funext q i
    fin_cases i <;> rfl
  have hRd : R₀ = fun q => ![-U q,ℓ q] := by
    funext q i
    fin_cases i
    · simp [U]
    · rfl
  have hnd : n = fun q => ![n q 0,n q 1] := by
    funext q i
    fin_cases i <;> rfl
  have hHrad := seedMasterReduced_pair_radial
    (hX.differentiableAt two_ne_zero) (hZ.differentiableAt two_ne_zero)
  have hRrad := seedMasterReduced_pair_radial (differentiableAt_pi.mp hR 0)
    (differentiableAt_pi.mp hR 1)
  have hnrad := seedMasterReduced_pair_radial (differentiableAt_pi.mp hn 0)
    (differentiableAt_pi.mp hn 1)
  unfold seedMasterReducedAt at hRows
  dsimp only at hRows
  obtain ⟨hWave,hTransport,hMom⟩ := hRows
  rw [hHd, seedMasterReduced_pair_mixed hX hZ, seedMasterReduced_pair_principal hd hX hZ,
    hRd, seedHighPolarB₁_eq P a hp] at hWave
  have hXWave := congrFun hWave (0 : Fin 2)
  have hZWave := congrFun hWave (1 : Fin 2)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
    seedHighPolarK, seedHighPolarN, seedHighPolarX, seedHighPolarY] at hXWave hZWave
  have hRactual : radialSliceDeriv R₀ p = ![-radialSliceDeriv U p,radialSliceDeriv ℓ p] := by
    have hNeg : radialSliceDeriv U p = -radialSliceDeriv (fun q => R₀ q 0) p :=
      (seedUpper_sliceR (differentiableAt_pi.mp hR 0)).neg.deriv
    have heq : R₀ = (fun q => ![R₀ q 0,R₀ q 1]) := by
      funext q i
      fin_cases i <;> rfl
    conv_lhs => rw [heq, hRrad]
    rw [hNeg, neg_neg]
  rw [hRactual, hHd, hHrad, hRd] at hTransport
  have hUr := congrFun hTransport (0 : Fin 2)
  have hℓr := congrFun hTransport (1 : Fin 2)
  simp [Pi.add_apply, dotProduct, Fin.sum_univ_two, seedHighPolarJ, seedHighPolarD₁,
    seedHighPolarE, seedHighPolarF₀] at hUr hℓr
  have hnactual : radialSliceDeriv n p =
      ![radialSliceDeriv (fun q => n q 0) p,radialSliceDeriv (fun q => n q 1) p] := by
    conv_lhs => rw [hnd, hnrad]
  rw [hnactual, hHd, hHrad] at hMom
  have hn₀ := congrFun hMom (0 : Fin 2)
  have hn₁ := congrFun hMom (1 : Fin 2)
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    seedHighPolarB, seedHighPolarJ, seedHighPolarX, seedHighPolarY, polarColumns] at hn₀ hn₁
  refine ⟨?_,hZWave,?_,?_,hn₀,?_⟩
  · change 2*radialSliceDeriv (angularSliceDeriv X) p =
      radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p +
        (((a-2)*m-radialSliceDeriv D p/r)*X p+0*Z p) +
        ((-ν*A*r)*n p 0+0*n p 1) + 2*(A*(-U p)+(m*(A*r))*ℓ p) at hXWave
    simpa only [zero_mul,add_zero] using hXWave
  · dsimp only [ν,A,r,m,F,k] at *
    linear_combination -hUr
  · dsimp only [ν,A,r,m,F,k] at *
    linear_combination hℓr
  · dsimp only [m,k,r]
    linear_combination hn₁

end QG.Scalar.Laboratory
