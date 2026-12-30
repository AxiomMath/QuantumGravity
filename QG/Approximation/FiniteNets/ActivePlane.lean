import QG.Approximation.FiniteNets.Projections

/-! A real L² plane used only for the equal-time comparison. The orthogonal projection is defined on the original Schwartz slices. -/

noncomputable section
open Set Submodule InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

structure ActivePlane where
  dim : ℕ
  frame : Fin dim → Slice
  orthogonal : Orthonormal ℝ (inL2 ∘ frame)

namespace ActivePlane

variable (V : ActivePlane)

def space := span ℝ (range V.frame)

def write : Coord V.dim →L[ℝ] Slice :=
  ∑ i, (EuclideanSpace.proj i).smulRight (V.frame i)

theorem write_apply (x : Coord V.dim) : V.write x = ∑ i, x i • V.frame i := by
  rw [write,sum_apply]
  rfl

def read : Slice →L[ℝ] Coord V.dim :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin V.dim => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (innerSL ℝ (inL2 (V.frame i))).comp inL2)

theorem read_apply (x : Slice) (i) : V.read x i = ⟪inL2 (V.frame i),inL2 x⟫_ℝ := rfl

theorem ortho (i j) : ⟪inL2 (V.frame i),inL2 (V.frame j)⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp V.orthogonal i j

theorem read_write (a : Coord V.dim) : V.read (V.write a) = a := by
  ext i
  rw [read_apply,write_apply,map_sum,inner_sum]
  simp [real_inner_smul_right,V.ortho]

theorem adjoint (a : Coord V.dim) (x : Slice) :
    ⟪inL2 (V.write a),inL2 x⟫_ℝ = ⟪a,V.read x⟫_ℝ := by
  rw [write_apply,map_sum,sum_inner,PiLp.inner_apply]
  simp_rw [map_smul,real_inner_smul_left,read_apply,Real.inner_apply]

theorem isometry (a b : Coord V.dim) :
    ⟪inL2 (V.write a),inL2 (V.write b)⟫_ℝ = ⟪a,b⟫_ℝ := by
  rw [adjoint,read_write]

def project := V.write.comp V.read

theorem project_mem (x : Slice) : V.project x ∈ V.space := by
  rw [project,ContinuousLinearMap.comp_apply,write_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span (mem_range_self i))

theorem residual (x : Slice) {y : Slice} (hy : y ∈ V.space) :
    ⟪inL2 y,inL2 (x - V.project x)⟫_ℝ = 0 := by
  have he : V.read (x - V.project x) = 0 := by
    rw [map_sub,project,ContinuousLinearMap.comp_apply,read_write,sub_self]
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    rw [← read_apply,he]
    rfl
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add,inner_add_left,ha,hb,add_zero]
  | smul _ _ _ ha => rw [map_smul,real_inner_smul_left,ha,mul_zero]

theorem of_finite (S : Set Slice) (hs : S.Finite) : ∃ V : ActivePlane, V.space = span ℝ S := by
  let A := span ℝ S
  obtain ⟨d,hd,hspan,hind⟩ := exists_linearIndependent ℝ S
  let := (hs.subset hd).fintype
  let e := (Fintype.equivFin d).symm
  let f : Fin (Fintype.card d) → Slice := Subtype.val ∘ e
  let T := inL2.toLinearMap
  have hi : Function.Injective T := inL2_injective
  have hf : LinearIndependent ℝ f := hind.comp e e.injective
  have hF : span ℝ (range f) = A := by
    rw [show range f = d by unfold f; rw [e.surjective.range_comp,Subtype.range_coe]]
    exact hspan
  let w := gramSchmidtNormed ℝ (T ∘ f)
  have hall : span ℝ (range w) = A.map T := by
    rw [← hF,map_span,← range_comp]
    exact (span_gramSchmidtNormed_range (T ∘ f)).trans (span_gramSchmidt ℝ _)
  have hex (i) : ∃ x : Slice, T x = w i := by
    have h : w i ∈ span ℝ (range w) := subset_span (mem_range_self _)
    rw [hall] at h
    obtain ⟨x,_,hx⟩ := h
    exact ⟨x,hx⟩
  choose v hv using hex
  have he : T ∘ v = w := funext hv
  have ho : Orthonormal ℝ (T ∘ v) :=
    he.symm ▸ gramSchmidtNormed_orthonormal (hf.map' T (LinearMap.ker_eq_bot.mpr hi))
  refine ⟨⟨_,v,ho⟩,?_⟩
  change span ℝ (range v) = A
  apply map_injective_of_injective hi
  rw [map_span,← range_comp,he,hall]

end ActivePlane
end QG.Approximation
