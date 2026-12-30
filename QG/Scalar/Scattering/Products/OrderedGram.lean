import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite Gram form bounds for ordered products of incident inputs. -/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real quadratic form of a finite complex kernel. -/
def orderedForm (A : ι → ι → ℂ) (z : ι → ℂ) : ℝ :=
  (∑ i, ∑ l, conj (z i) * z l * A i l).re

/-- Domination on all coefficient families. -/
def OrderedGramLE (A B : ι → ι → ℂ) : Prop :=
  ∀ z, orderedForm A z ≤ orderedForm B z

theorem orderedForm_inner (u : ι → E) (z : ι → ℂ) :
    orderedForm (fun i l => ⟪u i, u l⟫_ℂ) z = ‖∑ i, z i • u i‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  simp_rw [orderedForm, sum_inner, inner_smul_left, inner_sum, inner_smul_right,
    Finset.mul_sum, mul_assoc]

/-- Multiplying entries by an extra Gram matrix preserves form domination. -/
theorem OrderedGramLE.mul_inner {A B : ι → ι → ℂ} (h : OrderedGramLE A B) (v : ι → E) :
    OrderedGramLE (fun i l => A i l * ⟪v i, v l⟫_ℂ)
      (fun i l => B i l * ⟪v i, v l⟫_ℂ) := by
  classical
  intro z
  let S := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let u (i : ι) : S := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let b := stdOrthonormalBasis ℂ S
  let c (k : Fin (Module.finrank ℂ S)) (i : ι) : ℂ := ⟪b k, u i⟫_ℂ
  have hInner (i l : ι) : ⟪v i, v l⟫_ℂ = ∑ k, conj (c k i) * c k l := by
    change ⟪u i, u l⟫_ℂ = _
    simpa only [c, inner_conj_symm] using (b.sum_inner_mul_inner (u i) (u l)).symm
  have hForm (M : ι → ι → ℂ) :
      orderedForm (fun i l => M i l * ⟪v i, v l⟫_ℂ) z =
        ∑ k, orderedForm M (fun i => z i * c k i) := by
    let d (i l : ι) (k : Fin (Module.finrank ℂ S)) :=
      conj (z i) * z l * (M i l * (conj (c k i) * c k l))
    calc
      _ = (∑ i, ∑ l, ∑ k, d i l k).re := by
        simp only [orderedForm, hInner, Finset.mul_sum, d]
      _ = (∑ k, ∑ i, ∑ l, d i l k).re := by
        apply congrArg Complex.re
        calc
          _ = ∑ i, ∑ k, ∑ l, d i l k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = _ := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => congrArg Complex.re ?_
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [d, map_mul]
        ring
  rw [hForm A, hForm B]
  exact Finset.sum_le_sum fun k _ => h (fun i => z i * c k i)

/-- The Gram factors may belong to different complex inner product spaces. -/
theorem OrderedGramLE.mul_prod_inner {κ : Type*} {V : κ → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]
    {A B : ι → ι → ℂ} (h : OrderedGramLE A B) (s : Finset κ) (v : ∀ k, ι → V k) :
    OrderedGramLE (fun i l => A i l * ∏ k ∈ s, ⟪v k i, v k l⟫_ℂ)
      (fun i l => B i l * ∏ k ∈ s, ⟪v k i, v k l⟫_ℂ) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty => simpa only [Finset.prod_empty, mul_one] using h
  | @insert k s hk ih =>
      simpa only [Finset.prod_insert hk, mul_assoc] using ih (h.mul_inner (v k))

private theorem orderedForm_zero (z : ι → ℂ) : orderedForm (fun _ _ => 0) z = 0 := by
  simp [orderedForm]

/-- A finite entrywise product of Gram matrices has nonnegative form. -/
theorem orderedForm_nonneg {κ : Type*} {V : κ → Type*}
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]
    (s : Finset κ) (v : ∀ k, ι → V k) (z : ι → ℂ) :
    0 ≤ orderedForm (fun i l => ∏ k ∈ s, ⟪v k i, v k l⟫_ℂ) z := by
  have hOne : OrderedGramLE (fun _ _ : ι => 0) (fun _ _ => 1) := by
    intro a
    rw [orderedForm_zero]
    have hNorm : 0 ≤ orderedForm (fun _ _ => ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) a := by
      rw [orderedForm_inner (fun _ : ι => (1 : ℂ))]
      exact sq_nonneg _
    simpa using hNorm
  simpa only [zero_mul, one_mul, orderedForm_zero] using hOne.mul_prod_inner s v z

end QG.Scalar.Scattering
