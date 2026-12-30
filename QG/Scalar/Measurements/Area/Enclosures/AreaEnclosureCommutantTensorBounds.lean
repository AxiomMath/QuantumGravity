import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantContractions
import Mathlib.Analysis.Matrix.Order

/-! Finite contracted Wick input waves on the ordered physical screen. -/

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Laboratory.Enlargement

open Matrix

private theorem contraction_gram_sub {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (a : ι → E) :
    (gram ℂ a - gram ℂ (A ∘ a)).PosSemidef := by
  have h := posSemidef_opNorm_smul_gram_sub_gram a A
  have h' := (posSemidef_gram ℂ a).smul
    (show 0 ≤ 1 - ‖A‖ ^ 2 from sub_nonneg.mpr
      (pow_le_one₀ (norm_nonneg _) hA))
  convert h.add h' using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  ring

private theorem tensor_gram_sub {ι E : Type} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) (A : Fin n → E →L[ℂ] E) (hA : ∀ j, ‖A j‖ ≤ 1) (a : ι → Fin n → E) :
    (gram ℂ (fun i => dialTensorPoint n (a i)) -
      gram ℂ (fun i => dialTensorPoint n (fun j => A j (a i j)))).PosSemidef := by
  induction n with
  | zero =>
      have h : (fun i => dialTensorPoint 0 (fun j => A j (a i j))) =
          (fun i => dialTensorPoint 0 (a i)) := by
        funext i
        congr 1
        funext j
        exact Fin.elim0 j
      rw [h, sub_self]
      exact Matrix.PosSemidef.zero
  | succ n ih =>
      let G := gram ℂ (fun i => a i 0)
      let H := gram ℂ (fun i => A 0 (a i 0))
      let U := gram ℂ (fun i => dialTensorPoint n (fun j => a i j.succ))
      let V := gram ℂ (fun i => dialTensorPoint n (fun j => A j.succ (a i j.succ)))
      have h₁ : (G - H).PosSemidef := contraction_gram_sub (A 0) (hA 0) _
      have h₂ : (U - V).PosSemidef := ih (fun j => A j.succ) (fun j => hA j.succ) _
      have hU : U.PosSemidef := posSemidef_gram ℂ _
      have hH : H.PosSemidef := posSemidef_gram ℂ _
      have hsum : ((G - H) ⊙ U + H ⊙ (U - V)).PosSemidef :=
        (h₁.hadamard hU).add (hH.hadamard h₂)
      convert hsum using 1
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.hadamard_apply, G, H, U, V,
        Matrix.gram_apply]
      rw [dialTensorPoint_inner (n + 1) (a i) (a j),
        dialTensorPoint_inner (n + 1) (fun j => A j (a i j)) (fun k => A k (a j k))]
      simp only [dialTensorPoint_inner, Fin.prod_univ_succ]
      ring

/-- Independent norm-one maps on the occupied slots contract the norm of
the entire finite sum, including all interference terms. -/
theorem dialTensorPoint_sum_contract {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) (A : Fin n → E →L[ℂ] E) (hA : ∀ j, ‖A j‖ ≤ 1)
    (a : ι → Fin n → E) (c : ι → ℂ) :
    ‖∑ i, c i • dialTensorPoint n (fun j => A j (a i j))‖ ≤
      ‖∑ i, c i • dialTensorPoint n (a i)‖ := by
  have h := (tensor_gram_sub n A hA a).dotProduct_mulVec_nonneg c
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, star_dotProduct_gram_mulVec,
    star_dotProduct_gram_mulVec, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hr := (Complex.le_def.mp h).1
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _) hr

end QG.Scalar.Laboratory.Enlargement
