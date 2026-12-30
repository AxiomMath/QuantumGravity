import QG.Boson.Shear
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Square summability of the finite-dimensional cubic contraction in the original white basis. -/

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReceiptCubicSquare

open QG.Boson QG.ScalarModel

set_option synthInstance.maxSize 512
set_option maxHeartbeats 350000

private theorem memℓp_two_iff {α : Type} {f : α → ℝ} :
    Memℓp f 2 ↔ Summable (fun i => f i ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem product_memℓp {α β : Type} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable (fun i => f i ^ 2)) (hg : Summable (fun j => g j ^ 2)) :
    Memℓp (fun p : α × β => f p.1 * g p.2) 2 := by
  apply memℓp_two_iff.mpr
  simpa only [mul_pow] using hf.mul_of_nonneg hg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

private theorem reindex_memℓp {α β : Type} (e : β ≃ α) (f : α → ℝ)
    (hf : Memℓp f 2) : Memℓp (fun j => f (e j)) 2 :=
  memℓp_two_iff.mpr (e.summable_iff.mpr (memℓp_two_iff.mp hf))

private def swapFirst : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapLast : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) :=
  (Equiv.refl ℕ).prodCongr (Equiv.prodComm ℕ ℕ)

private def rotate : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

section

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem inner_square (b : HilbertBasis ℕ ℝ X) (v : X) :
    Summable (fun n => ⟪v, b n⟫_ℝ ^ 2) :=
  (linear_square ((InnerProductSpace.toDual ℝ X) v) b).1

variable (A : RealTrilinear X) (b : HilbertBasis ℕ ℝ X)
  {ι : Type} [Fintype ι] (e : ι → X)
  (P : X →L[ℝ] X)
  (hP : ∀ u, P u = ∑ r, ⟪e r, u⟫_ℝ • e r)
  (hs : ∀ u, Summable (fun p : ℕ × ℕ => A u (b p.1) (b p.2) ^ 2))
  (swap₁ : ∀ u v w, A u v w = A v u w)
  (swap₂ : ∀ u v w, A u v w = A u w v)

include hP hs in
private theorem first_projected :
    Memℓp (fun p : ℕ × ℕ × ℕ => A (P (b p.1)) (b p.2.1) (b p.2.2)) 2 := by
  have hf (r : ι) :
      Memℓp (fun p : ℕ × ℕ × ℕ => ⟪e r, b p.1⟫_ℝ * A (e r) (b p.2.1) (b p.2.2)) 2 :=
    product_memℓp (fun i => ⟪e r, b i⟫_ℝ) (fun j : ℕ × ℕ => A (e r) (b j.1) (b j.2))
      (inner_square b (e r)) (hs (e r))
  have h := Memℓp.finsetSum Finset.univ (fun r _ => hf r)
  convert h using 1
  funext p
  simp only [hP (b p.1), map_sum, sum_apply,
    map_smul, smul_apply, smul_eq_mul]

include hP in
private theorem first_two_projected (T : X →L[ℝ] X) :
    Memℓp (fun p : ℕ × ℕ × ℕ => A (P (b p.1)) (P (b p.2.1)) (T (b p.2.2))) 2 := by
  have hf (r s : ι) :
      Memℓp (fun p : ℕ × ℕ × ℕ =>
        ⟪e r, b p.1⟫_ℝ * (⟪e s, b p.2.1⟫_ℝ * A (e r) (e s) (T (b p.2.2)))) 2 := by
    have hg := product_memℓp (fun j => ⟪e s, b j⟫_ℝ) (fun k => A (e r) (e s) (T (b k)))
      (inner_square b (e s)) (linear_square ((A (e r) (e s)).comp T) b).1
    exact product_memℓp (fun i => ⟪e r, b i⟫_ℝ)
      (fun q : ℕ × ℕ => ⟪e s, b q.1⟫_ℝ * A (e r) (e s) (T (b q.2)))
      (inner_square b (e r)) (memℓp_two_iff.mp hg)
  have h := Memℓp.finsetSum Finset.univ (fun r _ =>
    Memℓp.finsetSum Finset.univ (fun s _ => hf r s))
  convert h using 1
  funext p
  simp only [hP (b p.1), hP (b p.2.1), map_sum, sum_apply,
    map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

include hP hs swap₁ swap₂ in
private theorem projectedDifference :
    Summable (fun p : ℕ × ℕ × ℕ =>
      (A (b p.1) (b p.2.1) (b p.2.2) -
        A (b p.1 - P (b p.1)) (b p.2.1 - P (b p.2.1)) (b p.2.2 - P (b p.2.2))) ^ 2) := by
  have h₁ := first_projected A b e P hP hs
  have h₂ : Memℓp (fun p : ℕ × ℕ × ℕ => A (b p.1) (P (b p.2.1)) (b p.2.2)) 2 := by
    simp_rw [swap₁ (b _) (P (b _))]
    exact reindex_memℓp swapFirst (fun p => A (P (b p.1)) (b p.2.1) (b p.2.2)) h₁
  have h₃ : Memℓp (fun p : ℕ × ℕ × ℕ => A (b p.1) (b p.2.1) (P (b p.2.2))) 2 := by
    simp_rw [swap₂ (b _) (b _) (P (b _)), swap₁ (b _) (P (b _))]
    exact reindex_memℓp rotate.symm (fun p => A (P (b p.1)) (b p.2.1) (b p.2.2)) h₁
  have h₁₂ : Memℓp (fun p : ℕ × ℕ × ℕ => A (P (b p.1)) (P (b p.2.1)) (b p.2.2)) 2 :=
    first_two_projected A b e P hP (ContinuousLinearMap.id ℝ _)
  have h₁₃ : Memℓp (fun p : ℕ × ℕ × ℕ => A (P (b p.1)) (b p.2.1) (P (b p.2.2))) 2 := by
    simp_rw [swap₂ (P (b _)) (b _) (P (b _))]
    exact reindex_memℓp swapLast (fun p => A (P (b p.1)) (P (b p.2.1)) (b p.2.2)) h₁₂
  have h₂₃ : Memℓp (fun p : ℕ × ℕ × ℕ => A (b p.1) (P (b p.2.1)) (P (b p.2.2))) 2 := by
    simp_rw [swap₁ (b _) (P (b _)), swap₂ (P (b _)) (b _) (P (b _))]
    exact reindex_memℓp rotate (fun p => A (P (b p.1)) (P (b p.2.1)) (b p.2.2)) h₁₂
  have h₁₂₃ := first_two_projected A b e P hP P
  have h := ((((((h₁.add h₂).add h₃).sub h₁₂).sub h₁₃).sub h₂₃).add h₁₂₃)
  apply memℓp_two_iff.mp
  convert h using 1
  funext p
  simp only [map_sub, sub_apply, Pi.add_apply, Pi.sub_apply]
  ring

omit [CompleteSpace X] in
private theorem projection_expansion (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    [E.HasOrthogonalProjection] :
    ∃ e : Fin (Module.finrank ℝ E) → X, ∀ u, E.starProjection u = ∑ r, ⟪e r, u⟫_ℝ • e r := by
  let d := stdOrthonormalBasis ℝ E
  refine ⟨fun r => (d r : X), fun u => ?_⟩
  rw [d.starProjection_eq_sum_rankOne]
  simp only [sum_apply, InnerProductSpace.rankOne_apply]

end

variable {c : Constants} (a : Shear c) (b : WhiteBasis)

/-- The cubic form removed by restricting all three arguments to the complementary map. -/
def difference (P : realFrameSpace →L[ℝ] realFrameSpace) (u v w : realFrameSpace) : ℝ :=
  a.A u v w - a.A (u - P u) (v - P v) (w - P w)

theorem difference_swap₁ (P : realFrameSpace →L[ℝ] realFrameSpace) (u v w : realFrameSpace) :
    difference a P u v w = difference a P v u w := by
  exact congrArg₂ (fun x y : ℝ => x - y) (a.swap₁ u v w)
    (a.swap₁ (u - P u) (v - P v) (w - P w))

theorem difference_swap₂ (P : realFrameSpace →L[ℝ] realFrameSpace) (u v w : realFrameSpace) :
    difference a P u v w = difference a P u w v := by
  exact congrArg₂ (fun x y : ℝ => x - y) (a.swap₂ u v w)
    (a.swap₂ (u - P u) (v - P v) (w - P w))

/-- A finite sum of rank-one maps gives a square-summable cubic difference in the given basis. -/
theorem summable_projectedDifference_of_expansion {ι : Type} [Fintype ι]
    (e : ι → realFrameSpace) (P : realFrameSpace →L[ℝ] realFrameSpace)
    (hP : ∀ u, P u = ∑ r, ⟪e r, u⟫_ℝ • e r) :
    Summable (fun p : ℕ × ℕ × ℕ => (difference a P (b p.1) (b p.2.1) (b p.2.2)) ^ 2) :=
  projectedDifference a.A b e P hP (fun u => (a.hs b u).1) a.swap₁ a.swap₂

private local instance (E : Submodule ℝ realFrameSpace) [FiniteDimensional ℝ E] :
    E.HasOrthogonalProjection := by
  let : CompleteSpace E := E.closed_of_finiteDimensional.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace E

/-- Orthogonally removing a finite-dimensional real subspace leaves a cubic
difference with square-summable coefficients in the original white basis. -/
theorem summable_projectedDifference (E : Submodule ℝ realFrameSpace) [FiniteDimensional ℝ E] :
    let P := E.starProjection
    Summable (fun p : ℕ × ℕ × ℕ => (difference a P (b p.1) (b p.2.1) (b p.2.2)) ^ 2) := by
  obtain ⟨e, he⟩ := @projection_expansion realFrameSpace _ _ E ‹FiniteDimensional ℝ E› inferInstance
  exact summable_projectedDifference_of_expansion a b e E.starProjection he

end QG.Scalar.Binding.ReceiptCubicSquare
