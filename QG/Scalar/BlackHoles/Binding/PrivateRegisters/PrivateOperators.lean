import QG.ScalarModel.Processes
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Complex.Module

/-! A finite family of bounded operators can be read from a single positive partition. -/

noncomputable section

open QG.ScalarModel
open scoped ComplexConjugate ComplexOrder ComplexStarModule InnerProductSpace

namespace QG.Scalar.Binding.PrivateOperators

variable {H : Hilbert}

private def scale (T : selfAdjoint (Op H)) : ℝ :=
  (1 + ‖(T : Op H)‖)⁻¹

private def contraction (T : selfAdjoint (Op H)) : selfAdjoint (Op H) :=
  scale T • T

private theorem norm_contraction_le (T : selfAdjoint (Op H)) :
    ‖(contraction T : Op H)‖ ≤ 1 := by
  change ‖scale T • (T : Op H)‖ ≤ 1
  have h : 0 < 1 + ‖(T : Op H)‖ := by positivity
  rw [norm_smul, scale, Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  exact (inv_mul_le_iff₀ h).mpr (by linarith)

private theorem one_add_nonneg (T : Op H) (hT : IsSelfAdjoint T) (hn : ‖T‖ ≤ 1) :
    0 ≤ 1 + T := by
  have hsym : IsSelfAdjoint (1 + T) := (IsSelfAdjoint.one (Op H)).add hT
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_iff' _).mpr ⟨hsym, fun v => ?_⟩)
  apply Complex.nonneg_iff.mpr
  constructor
  · have hbound : |(⟪T v, v⟫_ℂ).re| ≤ ‖v‖ ^ 2 := calc
      _ ≤ ‖⟪T v, v⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖T v‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((T.le_opNorm v).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg v)))
          (norm_nonneg v)
      _ = _ := (pow_two _).symm
    have hlower := (abs_le.mp hbound).1
    have hv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [add_apply, one_apply_eq_self, inner_add_left, Complex.add_re, hv]
    linarith
  · symm
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm]
    exact (hsym.isSymmetric v v).symm

private def effects (A : Op H) : Fin 4 → Op H :=
  ![1 + (contraction (ℜ A) : Op H), 1 - (contraction (ℜ A) : Op H),
    1 + (contraction (ℑ A) : Op H), 1 - (contraction (ℑ A) : Op H)]

private theorem effects_nonneg (A : Op H) (j : Fin 4) : 0 ≤ effects A j := by
  have hplus (T : selfAdjoint (Op H)) : 0 ≤ 1 + (contraction T : Op H) :=
    one_add_nonneg _ (contraction T).property (norm_contraction_le T)
  have hminus (T : selfAdjoint (Op H)) : 0 ≤ 1 - (contraction T : Op H) := by
    rw [sub_eq_add_neg]
    exact one_add_nonneg _ (contraction T).property.neg (by simpa using norm_contraction_le T)
  fin_cases j
  · exact hplus (ℜ A)
  · exact hminus (ℜ A)
  · exact hplus (ℑ A)
  · exact hminus (ℑ A)

private theorem effects_sum (A : Op H) : (∑ j, effects A j) = (4 : ℂ) • (1 : Op H) := by
  rw [Fin.sum_univ_four]
  change 1 + (contraction (ℜ A) : Op H) + (1 - (contraction (ℜ A) : Op H)) +
      (1 + (contraction (ℑ A) : Op H)) + (1 - (contraction (ℑ A) : Op H)) = _
  rw [← Nat.cast_ofNat (R := ℂ) (n := 4), Nat.cast_smul_eq_nsmul ℂ]
  abel

private theorem read_contraction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E → H.E) (T : selfAdjoint (Op H)) {c p q : ℂ} (hc : c ≠ 0)
    (hp : ∀ v u, ⟪V v, (c • (1 + (contraction T : Op H))) (V u)⟫_ℂ = p * ⟪v, u⟫_ℂ)
    (hq : ∀ v u, ⟪V v, (c • (1 - (contraction T : Op H))) (V u)⟫_ℂ = q * ⟪v, u⟫_ℂ) :
    ∀ v u, ⟪V v, (T : Op H) (V u)⟫_ℂ = ((p - q) / (c * (2 * (scale T : ℂ)))) * ⟪v, u⟫_ℂ := by
  intro v u
  specialize hp v u
  specialize hq v u
  simp only [smul_apply, add_apply,
    sub_apply, one_apply_eq_self, inner_smul_right, inner_add_right,
    inner_sub_right] at hp hq
  have hcontract : ⟪V v, (contraction T : Op H) (V u)⟫_ℂ =
      (scale T : ℂ) * ⟪V v, (T : Op H) (V u)⟫_ℂ := by
    change ⟪V v, (scale T • (T : Op H)) (V u)⟫_ℂ = _
    rw [← Complex.coe_smul, smul_apply, inner_smul_right]
  rw [hcontract] at hp hq
  have hr : (scale T : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold scale
    positivity
  have hdenom : c * (2 * (scale T : ℂ)) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (by norm_num) hr)
  apply mul_left_cancel₀ hdenom
  conv_rhs => rw [← mul_assoc, mul_div_cancel₀ _ hdenom]
  linear_combination hp - hq

/-- Compressing a positive partition of size `4 * card ι + 1` to scalars compresses the
original finite operator family on the same isometry. -/
theorem positive_partition {ι : Type} [Fintype ι] (A : ι → Op H) :
    ∃ B : Fin (4 * Fintype.card ι + 1) → Op H,
      (∀ k, 0 ≤ B k) ∧ (∑ k, B k = 1) ∧
      ∀ (d : ℕ) (V : Iso (Dits d) H)
        (m : Fin (4 * Fintype.card ι + 1) → ℝ),
        (∀ k (v u : (Dits d).E),
          ⟪V v, B k (V u)⟫_ℂ = (m k : ℂ) * ⟪v, u⟫_ℂ) →
        ∃ coeff : ι → ℂ, ∀ k (v u : (Dits d).E),
          ⟪V v, A k (V u)⟫_ℂ = coeff k * ⟪v, u⟫_ℂ := by
  classical
  let N := 4 * Fintype.card ι + 1
  have hcard : Fintype.card (Option (ι × Fin 4)) = N := by
    simp [N, Fintype.card_option, Fintype.card_prod, Nat.mul_comm]
  let e : Option (ι × Fin 4) ≃ Fin N :=
    (Fintype.equivFin _).trans (finCongr hcard)
  let F : Option (ι × Fin 4) → Op H
    | none => 1
    | some (i, j) => effects (A i) j
  let c : ℂ := (N : ℂ)⁻¹
  have hN : (N : ℂ) ≠ 0 := by dsimp [N]; positivity
  let B : Fin N → Op H := fun k => c • F (e.symm k)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k
    have hF : ∀ x, 0 ≤ F x := by
      rintro (_ | ⟨i, j⟩)
      · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
      · exact effects_nonneg (A i) j
    have hc : 0 ≤ c := by
      change 0 ≤ ((N : ℂ)⁻¹)
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact_mod_cast (show 0 ≤ (N : ℝ)⁻¹ by positivity)
    exact smul_nonneg hc (hF _)
  · have hsum : (∑ x, F x) = (N : ℂ) • (1 : Op H) := by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      change 1 + ∑ i, ∑ j, effects (A i) j = _
      simp only [effects_sum, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      calc
        _ = (1 + (Fintype.card ι : ℂ) * 4) • (1 : Op H) := by rw [add_smul, one_smul]
        _ = _ := by congr 1; push_cast [N]; ring
    change (∑ k, c • F (e.symm k)) = 1
    rw [← Finset.smul_sum, e.symm.sum_comp F, hsum]
    exact inv_smul_smul₀ hN _
  · intro d V m hm
    let label (i : ι) (j : Fin 4) : ℂ := m (e (some (i, j)))
    have hread (i : ι) (j : Fin 4) (v u : (Dits d).E) :
        ⟪V v, (c • effects (A i) j) (V u)⟫_ℂ = label i j * ⟪v, u⟫_ℂ := by
      simpa only [B, Equiv.symm_apply_apply, label, F] using hm (e (some (i, j))) v u
    let a (i : ι) : ℂ := (label i 0 - label i 1) / (c * (2 * (scale (ℜ (A i)) : ℂ)))
    let b (i : ι) : ℂ := (label i 2 - label i 3) / (c * (2 * (scale (ℑ (A i)) : ℂ)))
    refine ⟨fun i => a i + Complex.I * b i, fun i v u => ?_⟩
    have hre : ⟪V v, ((ℜ (A i) : Op H)) (V u)⟫_ℂ = a i * ⟪v, u⟫_ℂ :=
      read_contraction V (ℜ (A i)) (inv_ne_zero hN) (hread i 0) (hread i 1) v u
    have him : ⟪V v, ((ℑ (A i) : Op H)) (V u)⟫_ℂ = b i * ⟪v, u⟫_ℂ :=
      read_contraction V (ℑ (A i)) (inv_ne_zero hN) (hread i 2) (hread i 3) v u
    rw [← realPart_add_I_smul_imaginaryPart (A i), add_apply,
      smul_apply, inner_add_right, inner_smul_right, hre, him,
      add_mul, mul_assoc]

end QG.Scalar.Binding.PrivateOperators
