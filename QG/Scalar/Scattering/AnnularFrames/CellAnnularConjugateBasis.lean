import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Module

/-! Hilbert bases fixed by an antiunitary involution. -/

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A complex antilinear isometry conjugates the inner product. -/
theorem antiunitary_inner (C : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪C x, C y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hi (z : H) : C (Complex.I • z) = -(Complex.I • C z) := by
    rw [map_smulₛₗ, Complex.conj_I, neg_smul]
  apply Complex.ext
  · rw [Complex.conj_re]
    change RCLike.re ⟪C x, C y⟫_ℂ = RCLike.re ⟪x, y⟫_ℂ
    simp only [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← map_add, ← map_sub, C.norm_map]
  · rw [Complex.conj_im]
    change RCLike.im ⟪C x, C y⟫_ℂ = -RCLike.im ⟪x, y⟫_ℂ
    rw [im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four]
    change (‖C x - Complex.I • C y‖ * ‖C x - Complex.I • C y‖ -
      ‖C x + Complex.I • C y‖ * ‖C x + Complex.I • C y‖) / 4 =
      -((‖x - Complex.I • y‖ * ‖x - Complex.I • y‖ -
      ‖x + Complex.I • y‖ * ‖x + Complex.I • y‖) / 4)
    rw [show C x - Complex.I • C y = C (x + Complex.I • y) by rw [map_add, hi, sub_eq_add_neg],
      show C x + Complex.I • C y = C (x - Complex.I • y) by rw [map_sub, hi, sub_neg_eq_add],
      C.norm_map, C.norm_map]
    ring

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

private def conjugationFixed (C : H ≃ₗᵢ⋆[ℂ] H) : Submodule ℝ H where
  carrier := {x | C x = x}
  zero_mem' := map_zero C
  add_mem' {x y} hx hy := by
    change C (x + y) = x + y
    rw [map_add, show C x = x from hx, show C y = y from hy]
  smul_mem' r x hx := by
    change C ((r : ℂ) • x) = (r : ℂ) • x
    rw [map_smulₛₗ, Complex.conj_ofReal, show C x = x from hx]

variable (C : H ≃ₗᵢ⋆[ℂ] H) (hCC : Involutive C)

private instance conjugationFixed_complete [CompleteSpace H] : CompleteSpace (conjugationFixed C) :=
  (isClosed_eq C.continuous continuous_id).completeSpace_coe

private def conjugationRealPart (x : H) : conjugationFixed C :=
  ⟨(1 / 2 : ℂ) • (x + C x), by
    change C ((1 / 2 : ℂ) • (x + C x)) = _
    have h : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    rw [map_smulₛₗ, h, map_add, hCC x, add_comm (C x)]⟩

private def conjugationImagPart (x : H) : conjugationFixed C :=
  ⟨(-Complex.I / 2 : ℂ) • (x - C x), by
    change C ((-Complex.I / 2 : ℂ) • (x - C x)) = _
    have h : conj (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
      rw [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
    rw [map_smulₛₗ, h, map_sub, hCC x, ← neg_sub, smul_neg, ← neg_smul, neg_div]⟩

private theorem conjugation_parts (x : H) :
    (conjugationRealPart C hCC x : H) + Complex.I • (conjugationImagPart C hCC x : H) = x := by
  change (1 / 2 : ℂ) • (x + C x) + Complex.I • ((-Complex.I / 2 : ℂ) • (x - C x)) = x
  have h : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
  rw [smul_smul, h]
  module

private theorem conjugationFixed_inner (x y : conjugationFixed C) :
    ⟪(x : H), (y : H)⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  have h := antiunitary_inner C (x : H) (y : H)
  rw [show C x = x from x.property, show C y = y from y.property] at h
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    change (⟪(x : H), (y : H)⟫_ℂ).im = (⟪x, y⟫_ℝ : ℂ).im
    rw [Complex.ofReal_im]
    linarith

private theorem conjugationBasis_orthonormal {I : Type*} (B : HilbertBasis I ℝ (conjugationFixed C)) :
    Orthonormal ℂ (fun i => (B i : H)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [conjugationFixed_inner, orthonormal_iff_ite.mp B.orthonormal]
  split_ifs <;> simp

private theorem conjugationBasis_total {I : Type*} (hCC : Involutive C) (B : HilbertBasis I ℝ (conjugationFixed C)) :
    (Submodule.span ℂ (range fun i => (B i : H)))ᗮ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  apply (Submodule.mem_bot (R := ℂ)).mpr
  have hinner (i : I) : ⟪(B i : H), x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
  let r := conjugationRealPart C hCC x
  let t := conjugationImagPart C hCC x
  have hparts : (r : H) + Complex.I • (t : H) = x := conjugation_parts C hCC x
  have hzero (i : I) : ⟪B i, r⟫_ℝ = 0 ∧ ⟪B i, t⟫_ℝ = 0 := by
    have he := hinner i
    rw [← hparts, inner_add_right, inner_smul_right, conjugationFixed_inner, conjugationFixed_inner] at he
    exact ⟨by simpa using congrArg Complex.re he, by simpa using congrArg Complex.im he⟩
  have hz (u : conjugationFixed C) (hu : ∀ i, ⟪B i, u⟫_ℝ = 0) : u = 0 := by
    apply B.repr.injective
    apply lp.ext
    funext i
    change B.repr u i = B.repr 0 i
    rw [B.repr_apply_apply, B.repr_apply_apply, inner_zero_right, hu]
  rw [← hparts, hz r (fun i => (hzero i).1), hz t (fun i => (hzero i).2)]
  simp

private theorem countable_conjugationBasis {I : Type*} [SeparableSpace H]
    (B : HilbertBasis I ℂ H) : Countable I := by
  let s (i : I) := Metric.ball (B i) (1 / 2)
  apply Pairwise.countable_of_isOpen_disjoint (s := s) _ (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hlt : dist (B i) (B j) < 1 :=
    (dist_triangle_left _ _ x).trans_lt (show dist x (B i) + dist x (B j) < 1 by
      have hi := Metric.mem_ball.mp hxi
      have hj := Metric.mem_ball.mp hxj
      linarith)
  have hsq : dist (B i) (B j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), B.orthonormal.norm_eq_one, B.orthonormal.norm_eq_one,
      B.orthonormal.inner_eq_zero hij]
    norm_num
  nlinarith [dist_nonneg (x := B i) (y := B j)]

/-- The real fixed space of an antiunitary involution supplies a countable
complex Hilbert basis pointwise fixed by that involution. -/
theorem exists_conjugationHilbertBasis [CompleteSpace H] [SeparableSpace H]
    (hCC : Involutive C) :
    ∃ (I : Type u) (_ : Countable I) (B : HilbertBasis I ℂ H), ∀ i, C (B i) = B i := by
  obtain ⟨s, B, _⟩ := exists_hilbertBasis ℝ (conjugationFixed C)
  let horth := conjugationBasis_orthonormal C B
  let htotal := conjugationBasis_total C hCC B
  let D := HilbertBasis.mkOfOrthogonalEqBot horth htotal
  refine ⟨s, countable_conjugationBasis D, D, ?_⟩
  intro i
  have hi : D i = (B i : H) :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth htotal) i
  rw [hi]
  exact (B i).property

end QG.Scalar.Scattering.AnnularFrame
