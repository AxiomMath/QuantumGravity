import QG.Scalar.Scattering.AnnularFrames.CellAnnularConjugateBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Restriction to the real space fixed by an antiunitary involution and
complex-linear extension from that space. -/

noncomputable section
open Function TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.DirectionReal

open private AnnularFrame.conjugationFixed AnnularFrame.conjugationFixed_complete
  AnnularFrame.conjugationRealPart AnnularFrame.conjugationImagPart
  AnnularFrame.conjugation_parts AnnularFrame.conjugationFixed_inner
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularConjugateBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
attribute [local instance] AnnularFrame.conjugationFixed_complete

variable (C : H ≃ₗᵢ⋆[ℂ] H) (hCC : Involutive C)

private theorem conj_I_smul (x : H) : C (Complex.I • x) = -(Complex.I • C x) := by
  rw [map_smulₛₗ, Complex.conj_I, neg_smul]

private theorem continuous_realPart : Continuous (AnnularFrame.conjugationRealPart C hCC) :=
  ((continuous_id.add C.continuous).const_smul (1 / 2 : ℂ)).subtype_mk _

private theorem continuous_imagPart : Continuous (AnnularFrame.conjugationImagPart C hCC) :=
  ((continuous_id.sub C.continuous).const_smul (-Complex.I / 2 : ℂ)).subtype_mk _

include hCC in
private theorem ext_on_fixed {A B : H →L[ℂ] H}
    (h : ∀ x : AnnularFrame.conjugationFixed C, A x = B x) : A = B := by
  ext x
  let r := AnnularFrame.conjugationRealPart C hCC x
  let i := AnnularFrame.conjugationImagPart C hCC x
  have hx : (r : H) + Complex.I • (i : H) = x := AnnularFrame.conjugation_parts C hCC x
  rw [← hx, map_add, map_add, map_smul, map_smul, h r, h i]

include hCC in
private theorem ext_inner_on_fixed {x y : H}
    (h : ∀ z : AnnularFrame.conjugationFixed C, ⟪(z : H), x⟫_ℂ = ⟪(z : H), y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro z
  let r := AnnularFrame.conjugationRealPart C hCC z
  let i := AnnularFrame.conjugationImagPart C hCC z
  have hz : (r : H) + Complex.I • (i : H) = z := AnnularFrame.conjugation_parts C hCC z
  rw [← hz, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, h r, h i]

/-- Restrict a complex operator which preserves the real fixed space. -/
def restrict (A : H →L[ℂ] H) (hA : Function.Commute C A) :
    AnnularFrame.conjugationFixed C →L[ℝ] AnnularFrame.conjugationFixed C where
  toFun x := ⟨A x, (hA x).trans (congrArg A x.property)⟩
  map_add' x y := Subtype.ext (map_add A (x : H) (y : H))
  map_smul' r x := Subtype.ext (map_smul A (r : ℂ) (x : H))
  cont := (A.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem restrict_apply (A : H →L[ℂ] H) (hA : Function.Commute C A) (x : AnnularFrame.conjugationFixed C) :
    (restrict C A hA x : H) = A x := rfl

/-- The complex-linear extension of a bounded map on the fixed real space. -/
def extend (T : AnnularFrame.conjugationFixed C →L[ℝ] AnnularFrame.conjugationFixed C) : H →L[ℂ] H := by
  let f (x : H) : H := (T (AnnularFrame.conjugationRealPart C hCC x) : H) +
    Complex.I • (T (AnnularFrame.conjugationImagPart C hCC x) : H)
  have ha (x y : H) : f (x + y) = f x + f y := by
    have hr : AnnularFrame.conjugationRealPart C hCC (x + y) =
        AnnularFrame.conjugationRealPart C hCC x + AnnularFrame.conjugationRealPart C hCC y := by
      apply Subtype.ext
      change (1 / 2 : ℂ) • ((x + y) + C (x + y)) =
        (1 / 2 : ℂ) • (x + C x) + (1 / 2 : ℂ) • (y + C y)
      rw [map_add]
      module
    have hi : AnnularFrame.conjugationImagPart C hCC (x + y) =
        AnnularFrame.conjugationImagPart C hCC x + AnnularFrame.conjugationImagPart C hCC y := by
      apply Subtype.ext
      change (-Complex.I / 2 : ℂ) • ((x + y) - C (x + y)) =
        (-Complex.I / 2 : ℂ) • (x - C x) + (-Complex.I / 2 : ℂ) • (y - C y)
      rw [map_add]
      module
    dsimp only [f]
    rw [hr, hi, map_add, map_add]
    simp only [Submodule.coe_add, smul_add]
    abel
  have hs (r : ℝ) (x : H) : f ((r : ℂ) • x) = (r : ℂ) • f x := by
    have hr : AnnularFrame.conjugationRealPart C hCC ((r : ℂ) • x) =
        r • AnnularFrame.conjugationRealPart C hCC x := by
      apply Subtype.ext
      change (1 / 2 : ℂ) • ((r : ℂ) • x + C ((r : ℂ) • x)) =
        (r : ℂ) • ((1 / 2 : ℂ) • (x + C x))
      rw [map_smulₛₗ, Complex.conj_ofReal]
      module
    have hi : AnnularFrame.conjugationImagPart C hCC ((r : ℂ) • x) =
        r • AnnularFrame.conjugationImagPart C hCC x := by
      apply Subtype.ext
      change (-Complex.I / 2 : ℂ) • ((r : ℂ) • x - C ((r : ℂ) • x)) =
        (r : ℂ) • ((-Complex.I / 2 : ℂ) • (x - C x))
      rw [map_smulₛₗ, Complex.conj_ofReal]
      module
    dsimp only [f]
    rw [hr, hi, map_smul, map_smul]
    simp only [Submodule.coe_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    module
  have hI (x : H) : f (Complex.I • x) = Complex.I • f x := by
    have hr : AnnularFrame.conjugationRealPart C hCC (Complex.I • x) = -AnnularFrame.conjugationImagPart C hCC x := by
      apply Subtype.ext
      change (1 / 2 : ℂ) • (Complex.I • x + C (Complex.I • x)) =
        -((-Complex.I / 2 : ℂ) • (x - C x))
      rw [conj_I_smul]
      module
    have hi : AnnularFrame.conjugationImagPart C hCC (Complex.I • x) = AnnularFrame.conjugationRealPart C hCC x := by
      apply Subtype.ext
      change (-Complex.I / 2 : ℂ) • (Complex.I • x - C (Complex.I • x)) =
        (1 / 2 : ℂ) • (x + C x)
      rw [conj_I_smul, sub_neg_eq_add, ← smul_add, smul_smul]
      have h : (-Complex.I / 2 : ℂ) * Complex.I = 1 / 2 := by
        rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]
      rw [h]
    dsimp only [f]
    rw [hr, hi, map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    change -_ + _ = _ + -_
    exact add_comm _ _
  refine
    { toFun := f
      map_add' := ha
      map_smul' := fun z x => ?_
      cont := ?_ }
  · change f (z • x) = z • f x
    calc
      f (z • x) = f ((z.re : ℂ) • x + Complex.I • ((z.im : ℂ) • x)) := by
        congr 1
        rw [smul_smul, mul_comm Complex.I, ← add_smul, Complex.re_add_im]
      _ = z • f x := by
        rw [ha, hs z.re x, hI ((z.im : ℂ) • x), hs z.im x, smul_smul, mul_comm Complex.I,
          ← add_smul, Complex.re_add_im]
  · exact (continuous_subtype_val.comp (T.continuous.comp (continuous_realPart C hCC))).add
      ((continuous_subtype_val.comp (T.continuous.comp (continuous_imagPart C hCC))).const_smul Complex.I)

theorem extend_apply (T : AnnularFrame.conjugationFixed C →L[ℝ] AnnularFrame.conjugationFixed C) (x : H) :
    extend C hCC T x = (T (AnnularFrame.conjugationRealPart C hCC x) : H) +
      Complex.I • (T (AnnularFrame.conjugationImagPart C hCC x) : H) := rfl

theorem extend_apply_fixed (T : AnnularFrame.conjugationFixed C →L[ℝ] AnnularFrame.conjugationFixed C) (x : AnnularFrame.conjugationFixed C) :
    extend C hCC T x = (T x : H) := by
  have hr : AnnularFrame.conjugationRealPart C hCC x = x := by
    apply Subtype.ext
    change (1 / 2 : ℂ) • ((x : H) + C x) = (x : H)
    rw [show C x = x from x.property]
    module
  have hi : AnnularFrame.conjugationImagPart C hCC x = 0 := by
    apply Subtype.ext
    change (-Complex.I / 2 : ℂ) • ((x : H) - C x) = 0
    rw [show C x = x from x.property, sub_self, smul_zero]
  rw [extend_apply, hr, hi, map_zero]
  change _ + Complex.I • (0 : H) = _
  rw [smul_zero, add_zero]

theorem extend_commutes (T : AnnularFrame.conjugationFixed C →L[ℝ] AnnularFrame.conjugationFixed C) :
    Function.Commute C (extend C hCC T) := by
  intro x
  let r := AnnularFrame.conjugationRealPart C hCC x
  let i := AnnularFrame.conjugationImagPart C hCC x
  have hx : (r : H) + Complex.I • (i : H) = x := AnnularFrame.conjugation_parts C hCC x
  have hr : C r = (r : H) := r.property
  have hi : C i = (i : H) := i.property
  have hr' : C (T r : H) = (T r : H) := (T r).property
  have hi' : C (T i : H) = (T i : H) := (T i).property
  change C (extend C hCC T x) = extend C hCC T (C x)
  rw [← hx, map_add, map_smul, extend_apply_fixed, extend_apply_fixed,
    map_add, conj_I_smul, hr', hi', map_add, conj_I_smul, hr, hi,
    map_add, map_neg, map_smul, extend_apply_fixed, extend_apply_fixed]

theorem extend_restrict (A : H →L[ℂ] H) (hA : Function.Commute C A) :
    extend C hCC (restrict C A hA) = A :=
  ext_on_fixed C hCC (fun x => (extend_apply_fixed C hCC _ x).trans (restrict_apply C A hA x))

theorem extend_mul (T S : AnnularFrame.conjugationFixed C →L[ℝ] AnnularFrame.conjugationFixed C) :
    extend C hCC (T * S) = extend C hCC T * extend C hCC S := by
  apply ext_on_fixed C hCC
  intro x
  change extend C hCC (T * S) x = extend C hCC T (extend C hCC S x)
  rw [extend_apply_fixed, extend_apply_fixed, extend_apply_fixed]
  rfl

variable [CompleteSpace H]

include hCC in
theorem adjoint_commutes (A : H →L[ℂ] H) (hA : Function.Commute C A) :
    Function.Commute C A.adjoint := by
  intro x
  apply ext_inner_left ℂ
  intro y
  calc
    ⟪y, C (A.adjoint x)⟫_ℂ =
        conj ⟪C y, A.adjoint x⟫_ℂ := by
      rw [← AnnularFrame.antiunitary_inner, hCC y]
    _ = conj ⟪A (C y), x⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]
    _ = conj ⟪C (A y), x⟫_ℂ := by rw [hA y]
    _ = ⟪A y, C x⟫_ℂ := by
      rw [← AnnularFrame.antiunitary_inner, hCC (A y)]
    _ = ⟪y, A.adjoint (C x)⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]

theorem restrict_adjoint (A : H →L[ℂ] H) (hA : Function.Commute C A) :
    (restrict C A hA).adjoint = restrict C A.adjoint (adjoint_commutes C hCC A hA) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  apply Complex.ofReal_injective
  rw [ContinuousLinearMap.adjoint_inner_right, ← AnnularFrame.conjugationFixed_inner,
    ← AnnularFrame.conjugationFixed_inner, restrict_apply, restrict_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem extend_adjoint (T : AnnularFrame.conjugationFixed C →L[ℝ] AnnularFrame.conjugationFixed C) :
    extend C hCC T.adjoint = (extend C hCC T).adjoint := by
  apply ext_on_fixed C hCC
  intro x
  apply ext_inner_on_fixed C hCC
  intro y
  rw [extend_apply_fixed, ContinuousLinearMap.adjoint_inner_right, extend_apply_fixed,
    AnnularFrame.conjugationFixed_inner, AnnularFrame.conjugationFixed_inner,
    ContinuousLinearMap.adjoint_inner_right]

end QG.Scalar.Scattering.DirectionReal
