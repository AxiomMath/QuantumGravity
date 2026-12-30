import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarJets
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative

/-! The high polar momentum identity on the whole positive signed chart. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarEntries polarColumns polarEntries_derivative from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private def seedHighPolarX (_E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : ℝ × ℝ) : ℝ := polarA c a * p.2

private def seedHighPolarY (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : ℝ × ℝ) : ℝ := a*p.2^2*radialSliceDeriv E.fields.φ p/2

private def seedHighPolarW (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  a/c.gamma*((a+1)*p.2*E.fields.k p-3*E.fields.V p)+
    a/4*E.fields.V p*p.2^2*(radialSliceDeriv E.fields.φ p)^2

private def seedHighPolarM (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : ℝ × ℝ) : Block2 :=
  polarEntries (seedHighPolarX E a p) (seedHighPolarY E a p) (monopoleG E p) (seedHighPolarW E a p)

private def seedHighPolarB (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : ℝ × ℝ) : Block2 :=
  polarColumns (seedHighPolarX E a p) (seedHighPolarY E a p) (monopoleG E p)

private def seedHighPolarJ (E : SeedDiamondRawInputs e z τ b) (p : ℝ × ℝ) : Block2 :=
  !![0,E.fields.k p/p.2^2;0,0]

private def seedHighPolarB₁ (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : ℝ × ℝ) : Block2 :=
  deriv (fun s => seedHighPolarB E a (p.1,s)) p.2 + seedHighPolarB E a p * seedHighPolarJ E p

/-- The original high polar gauge columns and their exact derivative
on every positive neighboring leaf. -/
theorem SeedDiamondRawInputs.highPolar_columns_derivative
    (E : SeedDiamondRawInputs e z τ b) (a : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ E.U ×ˢ E.S) :
    let F := radialSliceDeriv E.fields.φ
    let Y' := a*p.2*F p+a*p.2^2*radialSliceDeriv F p/2
    HasDerivAt (fun s => seedHighPolarB E a (p.1,s))
      (polarColumns (polarA c a) Y' (radialSliceDeriv (monopoleG E) p)) p.2 := by
  intro F Y'
  have hO := E.open_u.prod E.open_s
  have hN := hO.mem_nhds hp
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hO E.fields.smooth.2.2
  have hFr := seedUpper_sliceR ((hF.contDiffAt hN).differentiableAt (by simp))
  have hGr := seedUpper_sliceR (((contDiffOn_snd.mul hU).contDiffAt hN).differentiableAt (by simp))
  have hY : HasDerivAt (fun s => seedHighPolarY E a (p.1,s)) Y' p.2 := by
    refine ((((hasDerivAt_id' p.2).pow 2).const_mul a).fun_mul hFr |>.div_const 2).congr_deriv ?_
    change (a*(2*p.2^1*1)*F p+a*p.2^2*radialSliceDeriv F p)/2 = Y'
    dsimp only [Y']
    ring
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun s => polarA c a*s) (polarA c a) p.2
    simpa only [mul_one] using (hasDerivAt_id' p.2).const_mul (polarA c a)
  · exact hasDerivAt_const _ _
  · exact hY
  · exact hGr

/-- On all positive-radius leaves of the same signed areal chart, the
linearized gauge momentum matrix obeys the original transport law. -/
theorem SeedDiamondRawInputs.highPolar_momentum_derivative
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2)
    {a : ℝ} (ha : 2 ≤ a) :
    let M := seedHighPolarM E a p
    let B := seedHighPolarB E a p
    let J := seedHighPolarJ E p
    let B₁ := seedHighPolarB₁ E a p
    HasDerivAt (fun s => seedHighPolarM E a (p.1,s))
      ((2 : ℝ) • (Bᵀ*B₁)-Jᵀ*M-M*J) p.2 := by
  intro M B J B₁
  let r := p.2
  let X s := seedHighPolarX E a (p.1,s)
  let Y s := seedHighPolarY E a (p.1,s)
  let F := radialSliceDeriv E.fields.φ
  let G s := monopoleG E (p.1,s)
  let W s := seedHighPolarW E a (p.1,s)
  let K s := E.fields.k (p.1,s)
  let V s := E.fields.V (p.1,s)
  let Yr := a*r*F p+a*r^2*radialSliceDeriv F p/2
  have hO := E.open_u.prod E.open_s
  have hN := hO.mem_nhds hp
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hO E.fields.smooth.2.2
  have hFr := seedUpper_sliceR ((hF.contDiffAt hN).differentiableAt (by simp))
  have hGr := seedUpper_sliceR (((contDiffOn_snd.mul hU).contDiffAt hN).differentiableAt (by simp))
  have hX : HasDerivAt X (polarA c a) r := by
    change HasDerivAt (fun s => polarA c a*s) (polarA c a) r
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul (polarA c a)
  have hY : HasDerivAt Y Yr r := by
    refine ((((hasDerivAt_id' r).pow 2).const_mul a).fun_mul hFr |>.div_const 2).congr_deriv ?_
    change (a*(2*r^1*1)*F p+a*r^2*radialSliceDeriv F p)/2 = Yr
    dsimp only [Yr]
    ring
  have hKr := E.radialConstraint hχ hz hp hr
  have hVr := E.fields.radialEinstein p hp hr
  have hW : HasDerivAt W (2*Y r*radialSliceDeriv (monopoleG E) p+
      K r/r^2*((X r)^2+(Y r)^2)) r := by
    have hLinear := ((((hasDerivAt_id' r).const_mul (a+1)).mul hKr).sub (hVr.const_mul 3)).const_mul
      (a/c.gamma)
    have hQuadratic := (((hVr.const_mul (a/4)).mul ((hasDerivAt_id' r).pow 2)).mul (hFr.fun_pow 2))
    refine (hLinear.add hQuadratic).congr_deriv ?_
    have hγ := QG.Geometry.gamma_pos c
    have hA : (polarA c a)^2 = a*(a-2)/c.gamma := Real.sq_sqrt
      (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ha)) hγ.le)
    have hWave := (E.highPolar_backgroundJets hχ hz hp hr).1
    change radialSliceDeriv (monopoleG E) p =
      (E.fields.k p * F p + E.fields.V p * (radialSliceDeriv F p + F p/p.2))/2 at hWave
    change a/c.gamma*((a+1)*1*E.fields.k p+(a+1)*p.2*
        (c.gamma/4*p.2*E.fields.k p*(F p)^2)-3*E.fields.k p) +
      ((a/4*E.fields.k p*p.2^2+a/4*E.fields.V p*(2*p.2^1*1))*(F p)^2+
        a/4*E.fields.V p*p.2^2*(2*(F p)^1*radialSliceDeriv F p)) =
      2*(a*p.2^2*F p/2)*radialSliceDeriv (monopoleG E) p+
        E.fields.k p/p.2^2*((polarA c a*p.2)^2+(a*p.2^2*F p/2)^2)
    rw [hWave,mul_pow,hA]
    field_simp [hγ.ne',hr.ne']
    ring
  have hB : deriv (fun s => seedHighPolarB E a (p.1,s)) p.2 =
      polarColumns (polarA c a) Yr (radialSliceDeriv (monopoleG E) p) :=
    (E.highPolar_columns_derivative a hp).deriv
  dsimp only [B₁,seedHighPolarB₁]
  rw [hB]
  exact polarEntries_derivative hX hY hGr hW

end QG.Scalar.Laboratory
