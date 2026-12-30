import QG.Recognition.Stone

/-! The field part of K2 with the literal punctured-neighbourhood quantifiers. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ}

theorem fieldIff (D : Dynamics H hbar) :
    FieldTest (Matrix.gram ℂ D.S.column) ↔
    ∀ z, D.S.vacuum ∈ (D.field z).operator.domain := by
  unfold FieldTest
  apply forall_congr'
  intro z
  rw [derivativeDomain (D.field z) (U := fun t => D.S.act (.disp (t • z))) (D.stone z).1]
  have he (b : ℝ) :
      ‖b⁻¹ • (D.S.act (.disp (b • z)) D.S.vacuum - D.S.vacuum)‖ ^ 2 =
        (2 - 2 * (Matrix.gram ℂ D.S.column [] [.disp (b • z)]).re) / b ^ 2 := by
    let w : Words := [.disp (b • z)]
    change ‖b⁻¹ • (D.S.column w - D.S.column [])‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, norm_sub_rev,
      norm_sub_sq (𝕜 := ℂ), columnUnit, columnUnit, RCLike.re_to_complex, Matrix.gram_apply]
    unfold w
    ring
  simp only [he]

end QG.Recognition
