import QG.Scalar.Scattering.PhaseSpace.MomentumLocality
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Operator.Extend

/-! Countably many local constant sections determine a bounded complex
operator on every fibre of a separable Hilbert bundle. -/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BindingSourceFubini (indicatorL2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℚ E] [IsScalarTower ℚ ℂ E]

private def denseGenerators [SeparableSpace E] (n : Bool × ℕ) : E :=
  if n.1 then Complex.I • denseSeq E n.2 else denseSeq E n.2

private def denseScalars [SeparableSpace E] : Submodule ℚ E :=
  Submodule.span ℚ (range denseGenerators)

private instance [SeparableSpace E] : Countable (denseScalars (E := E)) := by
  unfold denseScalars
  infer_instance

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [IsScalarTower ℚ ℂ E] in
private theorem denseScalars_dense [SeparableSpace E] :
    DenseRange ((↑) : denseScalars (E := E) → E) := by
  apply (denseRange_denseSeq E).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨denseSeq E n, Submodule.subset_span ⟨(false, n), rfl⟩⟩, rfl⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [IsScalarTower ℚ ℂ E] in
private theorem denseScalars_I [SeparableSpace E] (v : denseScalars (E := E)) :
    Complex.I • (v : E) ∈ denseScalars (E := E) := by
  refine Submodule.span_induction (p := fun x _ => Complex.I • x ∈ denseScalars)
    ?_ ?_ ?_ ?_ v.property
  · rintro _ ⟨⟨b, n⟩, rfl⟩
    cases b
    · exact Submodule.subset_span ⟨(true, n), rfl⟩
    · have hv : denseSeq E n ∈ denseScalars := Submodule.subset_span ⟨(false, n), rfl⟩
      change Complex.I • (Complex.I • denseSeq E n) ∈ denseScalars
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      exact Submodule.neg_mem _ hv
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [smul_add]
    exact Submodule.add_mem _ ha hb
  · intro q a _ ha
    rw [smul_comm]
    exact Submodule.smul_mem _ q ha

private def denseI [SeparableSpace E] (v : denseScalars (E := E)) : denseScalars (E := E) :=
  ⟨Complex.I • (v : E), denseScalars_I v⟩

set_option maxHeartbeats 750000 in
omit [IsScalarTower ℚ ℂ E] in
/-- Extend a bounded rational-linear map on the countable dense test
submodule to a complex-linear operator, using its exact imaginary-unit law. -/
private theorem exists_complexExtension [SeparableSpace E] [CompleteSpace E]
    (L : denseScalars (E := E) →ₗ[ℚ] E) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ v, ‖L v‖ ≤ C * ‖(v : E)‖) (hI : ∀ v, L (denseI v) = Complex.I • L v) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ C ∧ ∀ v : denseScalars, T (v : E) = L v := by
  let K := L.extendOfNorm (denseScalars (E := E)).subtype
  have hK (v : denseScalars (E := E)) : K v = L v :=
    LinearMap.extendOfNorm_eq denseScalars_dense ⟨C, hL⟩ v
  have hKI (v : E) : K (Complex.I • v) = Complex.I • K v := by
    refine denseScalars_dense.induction_on (p := fun v => K (Complex.I • v) = Complex.I • K v)
      v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro w
    change K (denseI w : E) = Complex.I • K w
    rw [hK, hK, hI]
  let R := K.toLinearMap.toAddMonoidHom.toRealLinearMap K.continuous
  have hR (r : ℂ) (v : E) : K (r • v) = r • K v := by
    have he (w : E) : r • w = r.re • w + r.im • (Complex.I • w) := by
      rw [← IsScalarTower.algebraMap_smul ℂ r.re w,
        ← IsScalarTower.algebraMap_smul ℂ r.im (Complex.I • w)]
      change r • w = (r.re : ℂ) • w + (r.im : ℂ) • (Complex.I • w)
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    rw [he v, he (K v)]
    change R (r.re • v + r.im • (Complex.I • v)) = _
    rw [map_add, map_smul, map_smul]
    exact congrArg (fun z => r.re • K v + r.im • z) (hKI v)
  let T : E →L[ℂ] E :=
    ⟨⟨⟨K, K.map_add⟩, hR⟩, K.continuous⟩
  have hBound (v : E) : ‖K v‖ ≤ C * ‖v‖ :=
    LinearMap.norm_extendOfNorm_apply_le (f := L) (e := (denseScalars (E := E)).subtype)
      denseScalars_dense C hL v
  exact ⟨T, T.opNorm_le_bound hC hBound, hK⟩

end QG.Scalar.Scattering
