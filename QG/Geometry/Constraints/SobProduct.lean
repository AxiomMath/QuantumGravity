import QG.Geometry.Constraints.TestProduct
import Mathlib.Analysis.Normed.Operator.Completeness

/-! Extend multiplication from the dense Schwartz tests to the completed
weighted Sobolev spaces. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

private def testProductRight (s d e : ℕ) (f : Test) :
    Test →ₗ[ℝ] Sob (s + 1) (d + e) :=
  (includeTest (s + 1) (d + e)).toLinearMap.comp (multiplyTest f)

private def sobProductRight (s d e : ℕ) (f : Test) :
    Sob (s + 1) e →L[ℝ] Sob (s + 1) (d + e) :=
  (testProductRight s d e f).extendOfNorm (includeTest (s + 1) e).toLinearMap

private theorem sobProductRight_test (s d e : ℕ) (f g : Test) :
    sobProductRight s d e f (includeTest (s + 1) e g) =
      includeTest (s + 1) (d + e) (multiplyTest f g) := by
  obtain ⟨C, _, hC⟩ := multiplyTest_bound s d e
  exact LinearMap.extendOfNorm_eq (dense_tests _ _)
    ⟨C * ‖includeTest (s + 1) d f‖, hC f⟩ g

private theorem sobProductRight_bound (s d e : ℕ) :
    ∃ C : ℝ, ∀ f : Test, ‖sobProductRight s d e f‖ ≤ C * ‖includeTest (s + 1) d f‖ := by
  obtain ⟨C, hC, h⟩ := multiplyTest_bound s d e
  refine ⟨C, fun f => ?_⟩
  exact LinearMap.opNorm_extendOfNorm_le (dense_tests _ _)
    (mul_nonneg hC.le (norm_nonneg _)) (h f)

private theorem sobProductRight_ext {s d e : ℕ}
    {A B : Sob (s + 1) e →L[ℝ] Sob (s + 1) (d + e)}
    (h : ∀ g : Test, A (includeTest (s + 1) e g) = B (includeTest (s + 1) e g)) :
    A = B :=
  DFunLike.coe_injective ((dense_tests _ _).equalizer A.continuous B.continuous (funext h))

private def testProductLeft (s d e : ℕ) :
    Test →ₗ[ℝ] Sob (s + 1) e →L[ℝ] Sob (s + 1) (d + e) where
  toFun := sobProductRight s d e
  map_add' f g := by
    apply sobProductRight_ext (s := s) (d := d) (e := e)
    intro t
    simp only [add_apply, sobProductRight_test, map_add, LinearMap.add_apply]
  map_smul' c f := by
    apply sobProductRight_ext (s := s) (d := d) (e := e)
    intro t
    simp only [RingHom.id_apply, smul_apply, sobProductRight_test, map_smul, LinearMap.smul_apply]

local instance (s d e : ℕ) : IsBoundedSMul ℝ (Sob s d →L[ℝ] Sob s e) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Sob s d →L[ℝ] Sob s e)

/-- Continuous bilinear multiplication on the completed spaces at order
`s+1`, with output offset `d+e`. -/
def sobMul (s d e : ℕ) :
    Sob (s + 1) d →L[ℝ] Sob (s + 1) e →L[ℝ] Sob (s + 1) (d + e) :=
  LinearMap.extendOfNorm (F := Sob (s + 1) e →L[ℝ] Sob (s + 1) (d + e))
    (testProductLeft s d e) (includeTest (s + 1) d).toLinearMap

theorem sobMul_test (s d e : ℕ) (f g : Test) :
    sobMul s d e (includeTest (s + 1) d f) (includeTest (s + 1) e g) =
      includeTest (s + 1) (d + e) (multiplyTest f g) := by
  have hd : DenseRange ((includeTest (s + 1) d).toLinearMap) := dense_tests _ _
  have hb : ∃ C, ∀ t : Test, ‖testProductLeft s d e t‖ ≤
      C * ‖(includeTest (s + 1) d).toLinearMap t‖ := sobProductRight_bound s d e
  have h := LinearMap.extendOfNorm_eq (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (F := Sob (s + 1) e →L[ℝ] Sob (s + 1) (d + e))
    (f := testProductLeft s d e) (e := (includeTest (s + 1) d).toLinearMap) hd hb f
  have hs := congrArg (fun L : Sob (s + 1) e →L[ℝ] Sob (s + 1) (d + e) =>
    L (includeTest (s + 1) e g)) h
  exact hs.trans (sobProductRight_test s d e f g)

end QG.Geometry
