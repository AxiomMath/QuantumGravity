import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

/-! Derivatives of the actual high polar gauge columns. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarB seedHighPolarJ seedHighPolarB₁
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem hasDerivAt_polarBlock {f₀₀ f₀₁ f₁₀ f₁₁ : ℝ → ℝ}
    {d₀₀ d₀₁ d₁₀ d₁₁ t : ℝ}
    (h₀₀ : HasDerivAt f₀₀ d₀₀ t) (h₀₁ : HasDerivAt f₀₁ d₀₁ t)
    (h₁₀ : HasDerivAt f₁₀ d₁₀ t) (h₁₁ : HasDerivAt f₁₁ d₁₁ t) :
    HasDerivAt (fun s => !![f₀₀ s,f₀₁ s;f₁₀ s,f₁₁ s]) !![d₀₀,d₀₁;d₁₀,d₁₁] t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact h₁₀
  · exact h₁₁

private theorem seedHighPolarB₁_eq (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) :
    let m := E.fields.k p/p.2^2
    let F := radialSliceDeriv E.fields.φ
    let Yr := a*p.2*F p+a*p.2^2*radialSliceDeriv F p/2
    seedHighPolarB₁ E a p =
      !![polarA c a,m*seedHighPolarX E a p;Yr,
        radialSliceDeriv (monopoleG E) p+m*seedHighPolarY E a p] := by
  intro m F Yr
  have hBr : deriv (fun s => seedHighPolarB E a (p.1,s)) p.2 =
      polarColumns (polarA c a) Yr (radialSliceDeriv (monopoleG E) p) :=
    (E.highPolar_columns_derivative a hp).deriv
  rw [seedHighPolarB₁,hBr]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [m,seedHighPolarB,seedHighPolarJ,polarColumns,Matrix.mul_apply,
      Matrix.add_apply,Fin.sum_univ_two] <;> ring

/-- Both slice derivatives of `B₁=B_r+BJ` are the literal derivatives
of the original high polar columns on neighboring leaves. The background
scalar partials in this identity are those computed by
`highPolar_backgroundJets`. -/
theorem SeedDiamondRawInputs.highPolar_B₁_derivatives
    (E : SeedDiamondRawInputs e z τ b) (a : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    let r := p.2
    let α := polarA c a
    let F := radialSliceDeriv E.fields.φ
    let Fr := radialSliceDeriv F
    let Fu := angularSliceDeriv F
    let Gr := radialSliceDeriv (monopoleG E)
    let m (q : ℝ × ℝ) := E.fields.k q/q.2^2
    let X := seedHighPolarX E a
    let Y := seedHighPolarY E a
    let Yr := a*r*F p+a*r^2*Fr p/2
    let Yu := a*r^2*Fu p/2
    let Yrr := a*F p+2*a*r*Fr p+a*r^2*radialSliceDeriv Fr p/2
    let Yru := a*r*Fu p+a*r^2*radialSliceDeriv Fu p/2
    HasDerivAt (fun s => seedHighPolarB₁ E a (p.1,s))
      !![0,radialSliceDeriv m p * X p + m p * α;Yrr,
        radialSliceDeriv Gr p + radialSliceDeriv m p * Y p + m p * Yr] r ∧
    HasDerivAt (fun t => seedHighPolarB₁ E a (t,r))
      !![0,angularSliceDeriv m p * X p;Yru,
        angularSliceDeriv Gr p + angularSliceDeriv m p * Y p + m p * Yu] p.1 := by
  intro r α F Fr Fu Gr m X Y Yr Yu Yrr Yru
  let O := E.U ×ˢ (E.S ∩ Ioi (0 : ℝ))
  have hO : IsOpen O := E.open_u.prod (E.open_s.inter isOpen_Ioi)
  have hSub : O ⊆ E.U ×ˢ E.S := fun _ h => ⟨h.1,h.2.1⟩
  have hpO : p ∈ O := ⟨hp.1,hp.2,hr⟩
  have hN := hO.mem_nhds hpO
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hO (E.fields.smooth.2.2.mono hSub)
  have hFr := (seedUpper_sliceSmooth hO hF).2
  have hGr := (seedUpper_sliceSmooth hO (contDiffOn_snd.mul hU)).2
  have hM : ContDiffOn ℝ ∞ m O := (E.fields.smooth.1.mono hSub).div
    (contDiffOn_snd.pow 2) (fun q hq => pow_ne_zero 2 (show 0 < q.2 from hq.2.2).ne')
  have hR : ∀ᶠ s in 𝓝 r, (p.1,s) ∈ O :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hN
  have hT : ∀ᶠ t in 𝓝 p.1, (t,r) ∈ O :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hN
  have hFr₀ := seedUpper_sliceR ((hF.contDiffAt hN).differentiableAt (by simp))
  have hFrr := seedUpper_sliceR ((hFr.contDiffAt hN).differentiableAt (by simp))
  have hFu := seedUpper_sliceU ((hF.contDiffAt hN).differentiableAt (by simp))
  have hFru := seedUpper_sliceU ((hFr.contDiffAt hN).differentiableAt (by simp))
  have hMixed : angularSliceDeriv Fr p = radialSliceDeriv Fu p :=
    (seedSlice_mixed ((hF.contDiffAt hN).of_le (by simp))).symm
  have hXr : HasDerivAt (fun s => X (p.1,s)) α r := by
    change HasDerivAt (fun s => α*s) α r
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul α
  have hYr : HasDerivAt (fun s => Y (p.1,s)) Yr r := by
    refine ((((hasDerivAt_id' r).pow 2).const_mul a).fun_mul hFr₀ |>.div_const 2).congr_deriv ?_
    change (a*(2*r^1*1)*F p+a*r^2*Fr p)/2 = Yr
    dsimp only [Yr]
    ring
  have hYu : HasDerivAt (fun t => Y (t,r)) Yu p.1 := (hFu.const_mul (a*r^2)).div_const 2
  have hYrR : HasDerivAt (fun s => a*s*F (p.1,s)+a*s^2*Fr (p.1,s)/2) Yrr r := by
    refine ((((hasDerivAt_id' r).const_mul a).mul hFr₀).add
      ((((hasDerivAt_id' r).pow 2).const_mul a).mul hFrr |>.div_const 2)).congr_deriv ?_
    change a*1*F p+a*r*Fr p+(a*(2*r^1*1)*Fr p+a*r^2*radialSliceDeriv Fr p)/2 = Yrr
    dsimp only [Yrr]
    ring
  have hYrU : HasDerivAt (fun t => a*r*F (t,r)+a*r^2*Fr (t,r)/2) Yru p.1 := by
    dsimp only [Yru]
    rw [← hMixed]
    exact (hFu.const_mul (a*r)).add ((hFru.const_mul (a*r^2)).div_const 2)
  have hMr := seedUpper_sliceR ((hM.contDiffAt hN).differentiableAt (by simp))
  have hMu := seedUpper_sliceU ((hM.contDiffAt hN).differentiableAt (by simp))
  have hGrr : HasDerivAt (fun s => Gr (p.1,s)) (radialSliceDeriv Gr p) r :=
    seedUpper_sliceR ((hGr.contDiffAt hN).differentiableAt (by simp))
  have hGru : HasDerivAt (fun t => Gr (t,r)) (angularSliceDeriv Gr p) p.1 :=
    seedUpper_sliceU ((hGr.contDiffAt hN).differentiableAt (by simp))
  have hR₁₁ : HasDerivAt (fun s => Gr (p.1,s)+m (p.1,s)*Y (p.1,s))
      (radialSliceDeriv Gr p+radialSliceDeriv m p*Y p+m p*Yr) r := by
    apply (hGrr.add (hMr.mul hYr)).congr_deriv
    change radialSliceDeriv Gr p+(radialSliceDeriv m p*Y p+m p*Yr) = _
    ring
  have hT₁₁ : HasDerivAt (fun t => Gr (t,r)+m (t,r)*Y (t,r))
      (angularSliceDeriv Gr p+angularSliceDeriv m p*Y p+m p*Yu) p.1 := by
    apply (hGru.add (hMu.mul hYu)).congr_deriv
    change angularSliceDeriv Gr p+(angularSliceDeriv m p*Y p+m p*Yu) = _
    ring
  constructor
  · have h := hasDerivAt_polarBlock (hasDerivAt_const r α) (hMr.mul hXr) hYrR
      hR₁₁
    exact h.congr_of_eventuallyEq (hR.mono fun s hs => seedHighPolarB₁_eq E a (hSub hs))
  · have h := hasDerivAt_polarBlock (hasDerivAt_const p.1 α) (hMu.mul_const (X p)) hYrU
      hT₁₁
    exact h.congr_of_eventuallyEq (hT.mono fun t ht => seedHighPolarB₁_eq E a (hSub ht))

end QG.Scalar.Laboratory
