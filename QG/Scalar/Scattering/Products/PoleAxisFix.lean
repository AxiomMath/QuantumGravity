import QG.Scalar.Scattering.Products.PoleReflection

/-! On the scalar or tensor sector, the two anti-linear turns span the original pole vector. -/

noncomputable section

open QG.ScalarModel QG.Scalar.Binding
open scoped ComplexConjugate Matrix

namespace QG.Scalar.Scattering

open BindingInternalRotation
open private turnAMatrix turnBMatrix from QG.Scalar.Scattering.Products.PoleReflection

theorem poleTurnA_inv : poleTurnA⁻¹ = poleTurnA := by
  apply Subtype.ext
  change turnAMatrixᴴ = turnAMatrix
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnAMatrix]

theorem poleTurnB_inv : poleTurnB⁻¹ = poleTurnB := by
  apply Subtype.ext
  change turnBMatrixᴴ = turnBMatrix
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnBMatrix]

private theorem pole_div_conj_mul (z : ℂ) : z / conj z * conj z = z := by
  by_cases h : conj z = 0
  · rw [h, div_zero, zero_mul]
    simpa only [Complex.conj_conj, map_zero] using (congrArg conj h).symm
  · exact div_mul_cancel₀ _ h

theorem poleAxisFix (v : Fibre) (hv : Screen (axis 2) v)
    (hp : v sc = 0 ∨ ∀ i j, v (tt i j) = 0) :
    ∃ a b : ℂ, v = a • poleAnti (spatial poleTurnA) v + b • poleAnti (spatial poleTurnB) v := by
  let A := poleAnti (spatial poleTurnA) v
  let B := poleAnti (spatial poleTurnB) v
  let x := v (tt 0 0)
  let y := v (tt 0 1)
  have hAs : A sc = conj (v sc) := poleAnti_scalar _ _
  have hBs : B sc = conj (v sc) := poleAnti_scalar _ _
  have hAx : A (tt 0 0) = conj x := congrArg Prod.fst (poleTurnA_pair v)
  have hAy : A (tt 0 1) = -conj y := congrArg Prod.snd (poleTurnA_pair v)
  have hBx : B (tt 0 0) = conj y := congrArg Prod.fst (poleTurnB_pair hv)
  have hBy : B (tt 0 1) = conj x := congrArg Prod.snd (poleTurnB_pair hv)
  have hA := poleTurnA_screen hv
  have hB := poleTurnB_screen hv
  rcases hp with hPure | hPure
  · let α := (x + Complex.I * y) / conj (x + Complex.I * y)
    let β := (x - Complex.I * y) / conj (x - Complex.I * y)
    let a := (α + β) / 2
    let b := (α - β) / (2 * Complex.I)
    let u : Fibre := a • A + b • B
    have hBcoef : (2 * Complex.I) * b = α - β := by
      dsimp only [b]
      rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    have hPlusCoef : a + Complex.I * b = α := by
      dsimp only [a]
      linear_combination (1 / 2 : ℂ) * hBcoef
    have hMinusCoef : a - Complex.I * b = β := by
      dsimp only [a]
      linear_combination -(1 / 2 : ℂ) * hBcoef
    have hPlus : u (tt 0 0) + Complex.I * u (tt 0 1) = x + Complex.I * y := by
      calc
        _ = (a + Complex.I * b) * conj (x + Complex.I * y) := by
          simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAx, hAy, hBx, hBy,
            map_add, map_mul, Complex.conj_I]
          linear_combination (b * conj y) * Complex.I_sq
        _ = _ := hPlusCoef ▸ pole_div_conj_mul _
    have hMinus : u (tt 0 0) - Complex.I * u (tt 0 1) = x - Complex.I * y := by
      calc
        _ = (a - Complex.I * b) * conj (x - Complex.I * y) := by
          simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAx, hAy, hBx, hBy,
            map_sub, map_mul, Complex.conj_I]
          linear_combination (b * conj y) * Complex.I_sq
        _ = _ := hMinusCoef ▸ pole_div_conj_mul _
    refine ⟨a, b, screen_ext_axis v u hv
      (QG.Boson.screen_add (QG.Boson.screen_smul a hA) (QG.Boson.screen_smul b hB)) ?_ ?_ ?_⟩
    · simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAs, hBs, hPure, map_zero,
        mul_zero, add_zero]
    · change x = u (tt 0 0)
      linear_combination -(1 / 2 : ℂ) * hPlus - (1 / 2 : ℂ) * hMinus
    · change y = u (tt 0 1)
      linear_combination (Complex.I / 2) * hPlus - (Complex.I / 2) * hMinus -
        (u (tt 0 1) - y) * Complex.I_sq
  · let a := v sc / conj (v sc)
    refine ⟨a, 0, ?_⟩
    change v = a • A + (0 : ℂ) • B
    rw [zero_smul, add_zero]
    refine screen_ext_axis v (a • A) hv (QG.Boson.screen_smul a hA) ?_ ?_ ?_
    · simp only [Pi.smul_apply, smul_eq_mul, hAs, a, pole_div_conj_mul]
    · simp only [Pi.smul_apply, smul_eq_mul, hAx, x, hPure, map_zero, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, hAy, y, hPure, map_zero, neg_zero, mul_zero]

end QG.Scalar.Scattering
