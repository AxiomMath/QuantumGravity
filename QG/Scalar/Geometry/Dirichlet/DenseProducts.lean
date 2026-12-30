import QG.Geometry.Constraints.TestProduct
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extension of two-variable estimates on dense real Schwartz inputs. -/

noncomputable section
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- The domain norms can be different, and the input maps need not be injective. -/
theorem extend_test_bilinear (j : Test →L[ℝ] X) (k : Test →L[ℝ] Y)
    (hj : DenseRange j) (hk : DenseRange k) (T : Test →ₗ[ℝ] Test →ₗ[ℝ] Z)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ f g, ‖T f g‖ ≤ C * ‖j f‖ * ‖k g‖) :
    ∃ B : X →L[ℝ] Y →L[ℝ] Z, ∀ f g, B (j f) (k g) = T f g := by
  let A (f : Test) := (T f).extendOfNorm k.toLinearMap
  have ha (f g : Test) : A f (k g) = T f g :=
    LinearMap.extendOfNorm_eq hk ⟨C * ‖j f‖, hT f⟩ g
  have hb (f : Test) : ‖A f‖ ≤ C * ‖j f‖ :=
    LinearMap.opNorm_extendOfNorm_le hk (mul_nonneg hC (norm_nonneg _)) (hT f)
  have hext {P Q : Y →L[ℝ] Z} (h : ∀ g, P (k g) = Q (k g)) : P = Q :=
    DFunLike.coe_injective (hk.equalizer P.continuous Q.continuous (funext h))
  let L : Test →ₗ[ℝ] Y →L[ℝ] Z :=
    { toFun := A
      map_add' := fun f g => hext fun t => by
        simp only [add_apply, ha, map_add, LinearMap.add_apply]
      map_smul' := fun c f => hext fun t => by
        simp only [RingHom.id_apply, smul_apply, ha, map_smul, LinearMap.smul_apply] }
  refine ⟨L.extendOfNorm j.toLinearMap, fun f g => ?_⟩
  have h : L.extendOfNorm j.toLinearMap (j f) = L f :=
    LinearMap.extendOfNorm_eq hj ⟨C, hb⟩ f
  rw [h]
  exact ha f g

end QG.Scalar.Geometry.Dirichlet
