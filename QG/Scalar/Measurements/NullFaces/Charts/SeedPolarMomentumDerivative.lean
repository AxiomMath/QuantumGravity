import QG.Scalar.Measurements.NullFaces.Charts.SeedLowPolarConstraint

/-! The radial momentum identity on the original high polar cut. -/

noncomputable section

open Set QG.Canonical.Null Matrix
open QG.ScalarModel (Constants Realized Label Test)
open QG.ScalarModel.Null (Completion Seed Param Block2 Duo dot2 polarA)
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
variable {z : Label} {τ b : ℝ}

private theorem SeedDiamondRawInputs.realize_polar_scalar_smooth
    (D : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {r : ℝ}
    (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) :
    let A := D.realize hχ hz
    ContDiffAt ℝ ∞ (φr A) r ∧ ContDiffAt ℝ ∞ (φu A) r := by
  intro A
  have hNear : ((0 : ℝ),r) ∈ D.U ×ˢ D.S := ⟨D.zero_u,D.arc ⟨hr.1.le,hr.2⟩⟩
  have hOpen := (D.open_u.prod D.open_s).mem_nhds hNear
  have hLine : ContDiff ℝ ∞ (fun r : ℝ => ((0 : ℝ),r)) := contDiff_const.prodMk contDiff_id
  obtain ⟨hu,hf⟩ := seedUpper_sliceSmooth (D.open_u.prod D.open_s) D.fields.smooth.2.2
  exact ⟨(hf.contDiffAt hOpen).comp r hLine.contDiffAt,
    (hu.contDiffAt hOpen).comp r hLine.contDiffAt⟩

/-- The positive high-mode angular parameter changes only the lapse
term once the literal dipole is separated. The signed radial Einstein
and wave equations fix its exact differentiated off-diagonal. -/
theorem SeedDiamondRawInputs.realize_polarW_derivative
    (D : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {r a : ℝ}
    (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) (ha : 2 ≤ a) :
    let A := D.realize hχ hz
    let G s := s * φu A s
    HasDerivAt (polarW A a)
      (2 * (polarC A a r 1) * deriv G r + A.k (0,r) / r^2 *
        dot2 (polarC A a r) (polarC A a r)) r := by
  intro A G
  let K s := A.k (0,s)
  let C := c₁ A
  obtain ⟨hF, hU⟩ := D.realize_polar_scalar_smooth hχ hz hr
  have hF := hF.differentiableAt (by simp)
  have hU := hU.differentiableAt (by simp)
  have hC : DifferentiableAt ℝ C r := ((hasDerivAt_id' r).pow 2).differentiableAt.fun_mul hF
  have hG : DifferentiableAt ℝ G r := (hasDerivAt_id' r).differentiableAt.fun_mul hU
  have hK := D.realize_radialConstraint hχ hz hr
  have hLow := D.realize_lowPolar_derivative hχ hz hr
  change HasDerivAt K (c.gamma/4 * r * K r * (φr A r)^2) r at hK
  change HasDerivAt (lowW A) (C r * deriv G r - deriv C r * G r + r^2 * K r * (φr A r)^2) r at hLow
  have hDecompose : polarW A a = fun s => a/2 * (lowW A s + C s * G s) +
      a*(a-2)/c.gamma * (s*K s) := by
    funext s
    simp only [lowW,polarW,C,G,K]
    ring
  rw [hDecompose]
  have hW := ((hLow.add (hC.hasDerivAt.fun_mul hG.hasDerivAt)).const_mul (a/2)).add
    (((hasDerivAt_id' r).fun_mul hK).const_mul (a*(a-2)/c.gamma))
  refine hW.congr_deriv ?_
  have hγ := QG.Geometry.gamma_pos c
  have hA : (polarA c a)^2 = a*(a-2)/c.gamma := Real.sq_sqrt
    (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ha)) hγ.le)
  simp only [polarC, dot2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← pow_two, mul_pow, hA]
  dsimp only [C, c₁, K]
  field_simp [hγ.ne',hr.1.ne']
  ring

private def polarEntries (x y z w : ℝ) : Block2 :=
  !![x^2 + y^2,w; 2*y*z-w,z^2]

private def polarColumns (x y z : ℝ) : Block2 := !![x,0;y,z]

/-- The literal two gauge columns are smooth through each positive cut
of the original signed seed. -/
theorem SeedDiamondRawInputs.realize_polarB_contDiffAt
    (D : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {r : ℝ} (a : ℝ)
    (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) :
    ContDiffAt ℝ ∞ (polarB (D.realize hχ hz) a) r := by
  obtain ⟨hF, hU⟩ := D.realize_polar_scalar_smooth hχ hz hr
  let E : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  refine E.contDiff.contDiffAt.comp r (f := fun s i j => polarB (D.realize hχ hz) a s i j) ?_
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const.mul contDiffAt_id
  · exact contDiffAt_const
  · exact (((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul hF).div_const 2)
  · exact contDiffAt_id.mul hU

private theorem polarEntries_derivative {r m x' y' z' : ℝ} {X Y Z W : ℝ → ℝ}
    (hX : HasDerivAt X x' r) (hY : HasDerivAt Y y' r) (hZ : HasDerivAt Z z' r)
    (hW : HasDerivAt W (2 * Y r * z' + m * ((X r)^2 + (Y r)^2)) r) :
    let M := polarEntries (X r) (Y r) (Z r) (W r)
    let B := polarColumns (X r) (Y r) (Z r)
    let J : Block2 := !![0,m;0,0]
    let B₁ := polarColumns x' y' z' + B*J
    HasDerivAt (fun s => polarEntries (X s) (Y s) (Z s) (W s))
      ((2 : ℝ) • (Bᵀ * B₁) - Jᵀ*M - M*J) r := by
  intro M B J B₁
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h₀₀ : HasDerivAt (fun s => (X s)^2 + (Y s)^2)
      (2 * X r * x' + 2 * Y r * y') r := by
    simpa using (hX.fun_pow 2).fun_add (hY.fun_pow 2)
  have h₁₀ : HasDerivAt (fun s => 2 * Y s * Z s - W s)
      (2 * (y' * Z r + Y r * z') - (2 * Y r * z' + m * ((X r)^2 + (Y r)^2))) r := by
    simpa [mul_assoc] using ((hY.fun_mul hZ).const_mul 2).fun_sub hW
  have h₁₁ : HasDerivAt (fun s => (Z s)^2) (2 * Z r * z') r := by
    simpa using hZ.fun_pow 2
  fin_cases i <;> fin_cases j
  · refine h₀₀.congr_deriv ?_
    change _ = ((2 : ℝ) • (Bᵀ * B₁) - Jᵀ * M - M * J) 0 0
    norm_num [M,B,J,B₁,polarColumns,polarEntries,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring
  · refine hW.congr_deriv ?_
    change _ = ((2 : ℝ) • (Bᵀ * B₁) - Jᵀ * M - M * J) 0 1
    norm_num [M,B,J,B₁,polarColumns,polarEntries,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring
  · refine h₁₀.congr_deriv ?_
    change _ = ((2 : ℝ) • (Bᵀ * B₁) - Jᵀ * M - M * J) 1 0
    norm_num [M,B,J,B₁,polarColumns,polarEntries,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring
  · refine h₁₁.congr_deriv ?_
    change _ = ((2 : ℝ) • (Bᵀ * B₁) - Jᵀ * M - M * J) 1 1
    norm_num [M,B,J,B₁,polarColumns,polarEntries,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring

/-- The full second matrix identity of Volume III `sp:III:char-matrixident`
holds on each original positive cut, with the identical canonical
momentum matrix, gauge columns and connection. -/
theorem SeedDiamondRawInputs.realize_polarM_derivative
    (D : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {r a : ℝ}
    (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) (ha : 2 ≤ a) :
    let A := D.realize hχ hz
    let M := polarM A a r
    let B := polarB A a r
    let J := polarJ A r
    let B₁ := deriv (polarB A a) r + B*J
    HasDerivAt (polarM A a) ((2 : ℝ) • (Bᵀ * B₁) - Jᵀ*M - M*J) r := by
  intro A M B J B₁
  let X s := polarA c a * s
  let Y s := a*s^2*φr A s/2
  let Z s := s*φu A s
  obtain ⟨hF, hU⟩ := D.realize_polar_scalar_smooth hχ hz hr
  have hF := hF.differentiableAt (by simp)
  have hU := hU.differentiableAt (by simp)
  have hX : HasDerivAt X (polarA c a) r := by
    simpa [X] using (hasDerivAt_id' r).const_mul (polarA c a)
  have hY : HasDerivAt Y (deriv Y r) r :=
    ((((hasDerivAt_id' r).pow 2).const_mul a).differentiableAt.fun_mul hF).div_const 2 |>.hasDerivAt
  have hZ : HasDerivAt Z (deriv Z r) r := ((hasDerivAt_id' r).differentiableAt.fun_mul hU).hasDerivAt
  have hW := D.realize_polarW_derivative hχ hz hr ha
  change HasDerivAt (polarW A a) (2 * Y r * deriv Z r + A.k (0,r)/r^2 *
    dot2 (polarC A a r) (polarC A a r)) r at hW
  have hW' : HasDerivAt (polarW A a) (2 * Y r * deriv Z r + A.k (0,r)/r^2 *
      ((X r)^2 + (Y r)^2)) r := by
    simpa only [dot2,polarC,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,X,Y,pow_two] using hW
  have hBEq : polarB A a = fun s => polarColumns (X s) (Y s) (Z s) := by
    funext s
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hMEq : polarM A a = fun s => polarEntries (X s) (Y s) (Z s) (polarW A a s) := by
    funext s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polarEntries,polarM,polarC,polarG,dot2,Fin.sum_univ_two,X,Y,Z,pow_two,mul_assoc]
  have hBD : HasDerivAt (polarB A a) (polarColumns (polarA c a) (deriv Y r) (deriv Z r)) r := by
    rw [hBEq]
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hX
    · exact hasDerivAt_const _ _
    · exact hY
    · exact hZ
  dsimp only [M,B₁,B,J]
  have hBd : deriv (polarB A a) r = polarColumns (polarA c a) (deriv Y r) (deriv Z r) := hBD.deriv
  rw [hBd,hBEq,hMEq]
  exact polarEntries_derivative hX hY hZ hW'

end QG.Scalar.Laboratory
