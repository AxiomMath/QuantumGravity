import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePotentialRows

/-! Radial differentiation of the two dipole brackets. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarY from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarB₁ seedHighPolarJ seedHighPolarM
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarS seedHighPolarD₁ from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarBu seedHighPolarBu_hasDerivAt from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
open private seedHighPolarK seedHighPolarN seedHighPolarE seedHighPolarF₀
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
open private seedMaster_orbitSliceR from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private dipolePotentialC dipolePotentialU₁ dipolePotentialTau dipolePotentialBracket
  dipolePotential_backgroundSmooth dipolePotential_shapes dipolePotential_bracketDeriv
  dipolePotential_radialBracket dipolePotential_temporalBracket
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePotentialRows

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem dipolePotential_bracketCovariant (B P U Ur : Block2) (m : ℝ) :
    let J : Block2 := !![0,m;0,0]
    dipolePotentialBracket (P-B*J) U + dipolePotentialBracket B Ur =
      dipolePotentialBracket P U + dipolePotentialBracket B (Ur+U*J) := by
  intro J
  simp [J,dipolePotentialBracket,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private theorem dipolePotential_bracketMixed (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    let B₁ := seedHighPolarB₁ E 2 p
    let U₁ := dipolePotentialU₁ E p
    let w := seedMasterDipolePivot E
    let D := monopoleD E
    let F := radialSliceDeriv E.fields.φ
    let g := monopoleG E
    let β := c.gamma*g p*F p/2
    let Γ := c.gamma*(radialSliceDeriv (fun q => g q*F q) p + angularSliceDeriv E.fields.φ p*F p)
    dipolePotentialBracket B₁ U₁ =
      radialSliceDeriv (fun q => D q*radialSliceDeriv w q) p / 2 -
        angularSliceDeriv (radialSliceDeriv w) p - radialSliceDeriv (fun q => dipolePotentialTau E q*w q) p +
        β*radialSliceDeriv w p + w p*(Γ/4-(seedHighPolarB₁ E 2 p 1 1)*(c.gamma*F p/2)/2) := by
  intro B₁ U₁ w D F g β Γ
  let B := seedHighPolarB E 2
  let M := seedHighPolarM E 2 p
  let Bu := seedHighPolarBu E 2
  let S := seedHighPolarS E 2
  let J := seedHighPolarJ E p
  let Ju := angularSliceDeriv (seedHighPolarJ E) p
  let D₁ := seedHighPolarD₁ E p
  let K := seedHighPolarK E 2 p
  let N := seedHighPolarN E 2 p
  let E₁ := seedHighPolarE E 2 p
  let F₀ := seedHighPolarF₀ E 2 p
  let U := dipolePotentialU₁ E
  let m := E.fields.k p/p.2^2
  let C := dipolePotentialC E
  let Br := radialSliceDeriv B p
  let B₁r := radialSliceDeriv (seedHighPolarB₁ E 2) p
  let B₁u := angularSliceDeriv (seedHighPolarB₁ E 2) p
  let Bur := radialSliceDeriv Bu p
  let Ur := radialSliceDeriv U p
  let Sr := radialSliceDeriv S p
  let Dr := radialSliceDeriv D p
  have hBr : Br = B₁ - B p*J := by change _ = _ + B p*J - B p*J; abel
  have hMixed : B₁u = Bur + Bu p*J + B p*Ju := E.highPolar_mixedGauge 2 hp hr
  obtain ⟨hWave,hShift⟩ := E.highPolar_reducedGauge hχ hz hp hr (a := 2) le_rfl
  change B₁u+B₁u = Dr • B₁+D p • (B₁r+B₁*J)+K*B p+N*M+B₁*S p+B₁*S p at hWave
  change Sr = D₁*B₁+E₁*B p+F₀*M-Ju-S p*J+J*S p at hShift
  have hB : HasDerivAt (fun s => B (p.1,s)) Br p.2 :=
    (E.highPolar_columns_derivative 2 hp).differentiableAt.hasDerivAt
  have hBu : HasDerivAt (fun s => Bu (p.1,s)) Bur p.2 :=
    (seedHighPolarBu_hasDerivAt E 2 hp).differentiableAt.hasDerivAt
  have hS : HasDerivAt (fun s => S (p.1,s)) Sr p.2 :=
    (E.highPolar_shift_derivative hχ hz hp hr 2).differentiableAt.hasDerivAt
  have hB₁ : HasDerivAt (fun s => seedHighPolarB₁ E 2 (p.1,s)) B₁r p.2 :=
    (E.highPolar_B₁_derivatives 2 hp hr).1.differentiableAt.hasDerivAt
  have hU₀ := hBu.sub (hB.mul hS)
  have hUr : Ur = Bur - (Br*S p+B p*Sr) := hU₀.deriv
  have hU : HasDerivAt (fun s => U (p.1,s)) Ur p.2 := hU₀.congr_deriv hUr.symm
  have hCov : Ur + U p*J = B₁u - B₁*S p - B p*(D₁*B₁+E₁*B p+F₀*M) := by
    rw [hUr,hBr,hShift,hMixed]
    change _ - _ + (Bu p-B p*S p)*J = _
    noncomm_ring
  let R := Dr • B₁+D p • (B₁r+B₁*J)+K*B p+N*M
  have hHalf : B₁u-B₁*S p = (1/2 : ℝ) • R := by
    have h₂ : (2 : ℝ) • (B₁u-B₁*S p) = R := by
      rw [two_smul,sub_add_sub_comm,hWave]
      dsimp only [R]
      abel
    rw [← h₂,smul_smul]
    norm_num
  have hPatch : ∀ᶠ q in 𝓝 p, q ∈ (E.U ×ˢ E.S) ∩ (Set.univ ×ˢ Ioi (0 : ℝ)) :=
    ((E.open_u.prod E.open_s).inter (isOpen_univ.prod isOpen_Ioi)).eventually_mem ⟨hp,mem_univ _,hr⟩
  have hWr := dipolePotential_radialBracket E hχ hz hp hr
  change dipolePotentialBracket (B p) B₁ = radialSliceDeriv w p at hWr
  have hWrGerm : (fun q => dipolePotentialBracket (B q) (seedHighPolarB₁ E 2 q)) =ᶠ[𝓝 p]
      radialSliceDeriv w := hPatch.mono fun q hq => dipolePotential_radialBracket E hχ hz hq.1 hq.2.2
  have hwrr : radialSliceDeriv (radialSliceDeriv w) p =
      dipolePotentialBracket (B p) (B₁r+B₁*J) := by
    have hd : radialSliceDeriv (fun q => dipolePotentialBracket (B q) (seedHighPolarB₁ E 2 q)) p =
        dipolePotentialBracket Br B₁ + dipolePotentialBracket (B p) B₁r :=
      (dipolePotential_bracketDeriv hB hB₁).deriv
    rw [← seedMasterReduced_radial_congr hWrGerm,hd,hBr]
    calc
      _ = dipolePotentialBracket B₁ B₁ + dipolePotentialBracket (B p) (B₁r+B₁*J) :=
        dipolePotential_bracketCovariant (B p) B₁ B₁ B₁r m
      _ = _ := by simp only [dipolePotentialBracket]; ring
  let T (q : QuotientPoint) := D q * radialSliceDeriv w q - angularSliceDeriv w q - dipolePotentialTau E q*w q
  have hTGerm : (fun q => dipolePotentialBracket (B q) (U q)) =ᶠ[𝓝 p] T :=
    hPatch.mono fun q hq => dipolePotential_temporalBracket E hχ hz hq.1 hq.2.2
  have hTr : radialSliceDeriv T p = dipolePotentialBracket B₁ (U p) +
      dipolePotentialBracket (B p) (Ur+U p*J) := by
    have hd : radialSliceDeriv (fun q => dipolePotentialBracket (B q) (U q)) p =
        dipolePotentialBracket Br (U p) + dipolePotentialBracket (B p) Ur :=
      (dipolePotential_bracketDeriv hB hU).deriv
    rw [← seedMasterReduced_radial_congr hTGerm,hd,hBr]
    exact dipolePotential_bracketCovariant _ _ _ _ m
  have hBshape : B p = !![0,0;C p,g p] := (dipolePotential_shapes E p).1
  have hMshape : M = !![C p^2,C p*g p+w p;C p*g p-w p,g p^2] := (dipolePotential_shapes E p).2
  have hReduce : dipolePotentialBracket (B p) (Ur+U p*J) =
      (Dr * radialSliceDeriv w p + D p * radialSliceDeriv (radialSliceDeriv w) p)/2 -
        β * radialSliceDeriv w p + w p * (c.gamma/4*(E.fields.k p*(F p)^2 -
          g p*(radialSliceDeriv F p+F p/p.2))) := by
    rw [hCov,hHalf,← hWr,hwrr]
    dsimp only [R]
    rw [hBshape,hMshape]
    dsimp only [F₀,N,E₁,D₁,S,K,seedHighPolarF₀,seedHighPolarN,seedHighPolarE,
      seedHighPolarD₁,seedHighPolarK,β]
    simp [dipolePotentialBracket,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul]
    simp [Matrix.vecHead,Matrix.vecTail,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    dsimp only [C,dipolePotentialC,F]
    field_simp [hr.ne']
    ring
  have hNear := (E.open_u.prod E.open_s).mem_nhds hp
  obtain ⟨hF,_,hg,hw,hτ⟩ := dipolePotential_backgroundSmooth E
  have hwR := (seedUpper_sliceSmooth (E.open_u.prod E.open_s) hw).2.contDiffAt hNear
  have hwU := (seedUpper_sliceSmooth (E.open_u.prod E.open_s) hw).1.contDiffAt hNear
  have hD := (E.highPolar_coefficient_derivatives hχ hz hp hr).1.differentiableAt.hasDerivAt
  have hDwr : radialSliceDeriv (fun q => D q*radialSliceDeriv w q) p =
      Dr*radialSliceDeriv w p+D p*radialSliceDeriv (radialSliceDeriv w) p :=
    (hD.mul (seedMaster_orbitSliceR (hwR.differentiableAt (by simp)))).deriv
  have hMixedW : radialSliceDeriv (angularSliceDeriv w) p = angularSliceDeriv (radialSliceDeriv w) p := by
    exact seedSlice_mixed ((hw.contDiffAt hNear).of_le (by simp))
  have hTr' : radialSliceDeriv T p = radialSliceDeriv (fun q => D q*radialSliceDeriv w q) p -
      angularSliceDeriv (radialSliceDeriv w) p - radialSliceDeriv (fun q => dipolePotentialTau E q*w q) p := by
    have hDu := hD.mul (seedMaster_orbitSliceR (hwR.differentiableAt (by simp)))
    have hWur := seedMaster_orbitSliceR (hwU.differentiableAt (by simp))
    have hτw := (hτ.mul hw).contDiffAt hNear
    have h := ((hDu.sub hWur).sub (seedMaster_orbitSliceR (hτw.differentiableAt (by simp)))).deriv
    change radialSliceDeriv T p = Dr*radialSliceDeriv w p +
      D p*radialSliceDeriv (radialSliceDeriv w) p - radialSliceDeriv (angularSliceDeriv w) p -
        radialSliceDeriv (fun q => dipolePotentialTau E q*w q) p at h
    rwa [← hDwr,hMixedW] at h
  have hgR := seedMaster_orbitSliceR ((hg.contDiffAt hNear).differentiableAt (by simp))
  have hFR := seedMaster_orbitSliceR ((hF.contDiffAt hNear).differentiableAt (by simp))
  have hGF : radialSliceDeriv (fun q => g q*F q) p =
      radialSliceDeriv g p*F p+g p*radialSliceDeriv F p := (hgR.mul hFR).deriv
  have hB₁₁ : B₁ 1 1 = radialSliceDeriv g p + m*C p := by
    change seedHighPolarB₁ E 2 p 1 1 = _
    rw [seedHighPolarB₁_eq E 2 hp]
    change radialSliceDeriv g p + m*(2*p.2^2*F p/2) = radialSliceDeriv g p + m*C p
    dsimp only [C,dipolePotentialC,F]
    ring
  have hΓ : Γ/4 - B₁ 1 1*(c.gamma*F p/2)/2 =
      -(c.gamma/4*(E.fields.k p*(F p)^2-g p*(radialSliceDeriv F p+F p/p.2))) := by
    dsimp only [Γ]
    rw [hGF,hB₁₁]
    dsimp only [g,monopoleG,m,C,dipolePotentialC]
    field_simp [hr.ne']
    ring
  rw [hDwr,hΓ]
  rw [hTr',hReduce,hDwr] at hTr
  linarith only [hTr]

end QG.Scalar.Laboratory
