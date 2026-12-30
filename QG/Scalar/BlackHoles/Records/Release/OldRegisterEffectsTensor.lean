import QG.Scalar.BlackHoles.Records.Release.OldRegisterEffectsResolution
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! The first-slot row estimate on algebraic Hilbert tensor products. -/

noncomputable section

open Module
open scoped Classical InnerProductSpace TensorProduct

namespace QG.Scalar.Records.OldRegisterEffects

variable {ι E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem mapL_sum_left (s : Finset ι) (A : ι → E →L[ℂ] E) (B : G →L[ℂ] G) :
    TensorProduct.mapL (∑ i ∈ s, A i) B = ∑ i ∈ s, TensorProduct.mapL (A i) B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, TensorProduct.mapL_add_left, ih]

theorem mapL_sum_right (A : E →L[ℂ] E) (s : Finset ι) (B : ι → G →L[ℂ] G) :
    TensorProduct.mapL A (∑ i ∈ s, B i) = ∑ i ∈ s, TensorProduct.mapL A (B i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, TensorProduct.mapL_add_right, ih]

theorem mapL_isSymmetric {A : E →L[ℂ] E} {B : G →L[ℂ] G}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) : (TensorProduct.mapL A B).IsSymmetric := by
  intro x y
  change ⟪TensorProduct.mapL A B x, y⟫_ℂ = ⟪x, TensorProduct.mapL A B y⟫_ℂ
  induction x using TensorProduct.inductionOn with
  | tmul e g =>
    induction y using TensorProduct.inductionOn with
    | tmul e' g' =>
      simp only [TensorProduct.mapL_tmul, TensorProduct.inner_tmul]
      exact congrArg₂ (· * ·) (hA e e') (hB g g')
    | add x y hx hy => simp only [map_add, inner_add_right, hx, hy]
  | add x y hx hy => simp only [map_add, inner_add_left, hx, hy]

theorem isPositive_mul_self {A : E →L[ℂ] E} (hA : A.IsSymmetric) :
    (A * A).IsPositive := by
  constructor
  · intro x y
    change ⟪A (A x), y⟫_ℂ = ⟪x, A (A y)⟫_ℂ
    exact (hA (A x) y).trans (hA x (A y))
  · intro x
    change 0 ≤ (⟪A (A x), x⟫_ℂ).re
    have he : ⟪A (A x), x⟫_ℂ = ⟪A x, A x⟫_ℂ := hA (A x) x
    rw [he]
    exact (sq_nonneg _).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) (A x))

section Row

variable [Fintype ι] [CompleteSpace E]

/-- The first-leg positive resolution gives a contraction for arbitrary
bounded tail operators. The tail space can be an algebraic tensor power. -/
theorem row_norm_le (B : ι → E →L[ℂ] E) (hB : PositiveResolution B)
    (C : ι → G →L[ℂ] G) {d : ℝ} (hd : 0 ≤ d) (hC : ∀ i, ‖C i‖ ≤ d) :
    ‖∑ i, TensorProduct.mapL (B i) (C i)‖ ≤ d := by
  let R (i : ι) := CFC.sqrt (B i)
  have hR (i) : (R i).IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (B i))).isSymmetric
  have hSquare (i) : R i * R i = B i :=
    CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hB.positive i))
  let S (i : ι) : (E ⊗[ℂ] G) →L[ℂ] (E ⊗[ℂ] G) := TensorProduct.mapL (R i) 1
  have hSym (i) : (S i).IsSymmetric :=
    mapL_isSymmetric (hR i) ContinuousLinearMap.isPositive_one.isSymmetric
  have hSq (i) : S i * S i = TensorProduct.mapL (B i) (1 : G →L[ℂ] G) := by
    simp only [S, ← TensorProduct.mapL_mul, hSquare, mul_one]
  have hTotal : (∑ i, TensorProduct.mapL (B i) (1 : G →L[ℂ] G)) = 1 := by
    rw [← mapL_sum_left, hB.total]
    exact TensorProduct.mapL_id_id
  have hEnergy (x : E ⊗[ℂ] G) : ∑ i, ‖S i x‖^2 = ‖x‖^2 := calc
    _ = ∑ i, (⟪x, TensorProduct.mapL (B i) (1 : G →L[ℂ] G) x⟫_ℂ).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hSq i]
      exact congrArg Complex.re (hSym i x (S i x))
    _ = (⟪x, (∑ i, TensorProduct.mapL (B i) (1 : G →L[ℂ] G)) x⟫_ℂ).re := by
      simp only [sum_apply, inner_sum, Complex.re_sum]
    _ = _ := by
      rw [hTotal, one_apply_eq_self]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  let T (i : ι) : (E ⊗[ℂ] G) →L[ℂ] (E ⊗[ℂ] G) := TensorProduct.mapL 1 (C i)
  have hT (i) : ‖T i‖ ≤ d := (TensorProduct.norm_mapL_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC i))
  have hFactor (i) : S i * (T i * S i) = TensorProduct.mapL (B i) (C i) := by
    simp only [S, T, ← TensorProduct.mapL_mul, one_mul, mul_one, hSquare]
  have hEntry (i) (x y : E ⊗[ℂ] G) :
      ‖⟪y, TensorProduct.mapL (B i) (C i) x⟫_ℂ‖ ≤ d*(‖S i y‖ * ‖S i x‖) := by
    rw [← hFactor i]
    change ‖⟪y, S i (T i (S i x))⟫_ℂ‖ ≤ _
    have hInner : ⟪S i y, T i (S i x)⟫_ℂ = ⟪y, S i (T i (S i x))⟫_ℂ :=
      hSym i y (T i (S i x))
    rw [← hInner]
    calc
      _ ≤ ‖S i y‖ * ‖T i (S i x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖S i y‖ * (d * ‖S i x‖) :=
        mul_le_mul_of_nonneg_left ((T i).le_of_opNorm_le (hT i) _) (norm_nonneg _)
      _ = _ := by ring
  let A := ∑ i, TensorProduct.mapL (B i) (C i)
  have hPair (x y : E ⊗[ℂ] G) : ‖⟪y, A x⟫_ℂ‖ ≤ d*(‖y‖ * ‖x‖) := calc
    _ ≤ ∑ i, ‖⟪y, TensorProduct.mapL (B i) (C i) x⟫_ℂ‖ := by
      simp only [A, sum_apply, inner_sum]
      exact norm_sum_le _ _
    _ ≤ d * ∑ i, ‖S i y‖ * ‖S i x‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hEntry i x y
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hd
      simpa only [hEnergy, Real.sqrt_sq (norm_nonneg _)] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖S i y‖) (fun i => ‖S i x‖)
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  change ‖A x‖ ≤ d * ‖x‖
  by_cases hx : A x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg hd (norm_nonneg _)
  have h := hPair x (A x)
  have hInner : ‖⟪A x, A x⟫_ℂ‖ = ‖A x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow]
    change ‖((‖A x‖ : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [hInner] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  calc
    ‖A x‖ * ‖A x‖ = ‖A x‖^2 := (pow_two _).symm
    _ ≤ d*(‖A x‖ * ‖x‖) := h
    _ = (d*‖x‖)*‖A x‖ := by ring

end Row

end QG.Scalar.Records.OldRegisterEffects
