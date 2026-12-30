import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The greedy diagonal compression for a finite family of effects. -/

noncomputable section

open QG.ScalarModel
open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PrivateDiagonal

variable {H : Hilbert} {n : ℕ}

private theorem diagonal_prefix (A : Fin n → Op H) (m : ℕ)
    (h : ∀ j < m, j * n < Module.finrank ℂ H.E) :
    ∃ e : Fin m → H.E, (∀ i, ‖e i‖ = 1) ∧
      ∀ k i j, i < j → ⟪e i, A k (e j)⟫_ℂ = 0 := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ m ih =>
    obtain ⟨e, hn, hd⟩ := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self m)))
    let image : Fin m × Fin n → H.E := fun p => A p.2 (e p.1)
    let S := Submodule.span ℂ (Set.range image)
    let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range image)
    let : Fintype (Set.range image) := Fintype.ofFinite _
    have hdim : Module.finrank ℂ S ≤ m * n := by
      refine (finrank_span_le_card (Set.range image)).trans ?_
      rw [Set.toFinset_card]
      simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_range_le image
    have hproper : S < ⊤ := Submodule.lt_top_of_finrank_lt_finrank
      (hdim.trans_lt (h m (Nat.lt_succ_self m)))
    have hbot : Sᗮ ≠ ⊥ := fun hzero => hproper.ne (Submodule.orthogonal_eq_bot_iff.mp hzero)
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let u := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu : u ∈ Sᗮ := Sᗮ.smul_mem _ hv
    have hun : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    have hcross (k : Fin n) (i : Fin m) : ⟪u, A k (e i)⟫_ℂ = 0 :=
      (S.mem_orthogonal' u).mp hu _ (Submodule.subset_span ⟨(i, k), rfl⟩)
    refine ⟨Matrix.vecCons u e, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Matrix.cons_val_zero] using hun
      · simpa only [Matrix.cons_val_succ] using hn j
    · intro k i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j
        refine Fin.cases (fun hlt => (lt_irrefl _ hlt).elim) (fun b _ => ?_) j
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ] using hcross k b
      · intro j
        refine Fin.cases (fun hlt => (Fin.not_lt_zero _ hlt).elim) (fun b hlt => ?_) j
        have hab : a < b := Fin.succ_lt_succ_iff.mp hlt
        simpa only [Matrix.cons_val_succ] using hd k a b hab

/-- Greedy orthogonality gives `r*n+1` common diagonal axes for the positive effects. -/
theorem common_diagonal (A : Fin n → Op H) (hA : ∀ k, 0 ≤ A k) (hsum : ∑ k, A k = 1)
    (r : ℕ) (hdim : r * n * n < Module.finrank ℂ H.E) :
    ∃ e : Fin (r * n + 1) → H.E, Orthonormal ℂ e ∧
      (∀ k i j, i ≠ j → ⟪e i, A k (e j)⟫_ℂ = 0) ∧
      (∀ i k, 0 ≤ (⟪e i, A k (e i)⟫_ℂ).re) ∧
      (∀ i, ∑ k, (⟪e i, A k (e i)⟫_ℂ).re = 1) ∧
      (∀ i k, (⟪e i, A k (e i)⟫_ℂ).im = 0) := by
  obtain ⟨e, hn, hd⟩ := diagonal_prefix A (r * n + 1) fun j hj =>
    (Nat.mul_le_mul_right n (Nat.le_of_lt_succ hj)).trans_lt hdim
  have hpos (k : Fin n) : (A k).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (hA k)
  have hoff (k : Fin n) (i j : Fin (r * n + 1)) (hij : i ≠ j) : ⟪e i, A k (e j)⟫_ℂ = 0 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hd k i j hlt
    · rw [← (hpos k).inner_left_eq_inner_right, ← inner_conj_symm, hd k j i hgt, map_zero]
  have hid (u v : H.E) : ∑ k, ⟪u, A k v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [← inner_sum, ← sum_apply, hsum, one_apply_eq_self]
  refine ⟨e, ⟨hn, ?_⟩, hoff, fun i k => (hpos k).re_inner_nonneg_right (e i), ?_, ?_⟩
  · intro i j hij
    rw [← hid, Finset.sum_eq_zero fun k _ => hoff k i j hij]
  · intro i
    rw [← Complex.re_sum, hid, inner_self_eq_norm_sq_to_K, hn i]
    norm_num
  · intro i k
    exact (Complex.nonneg_iff.mp ((hpos k).inner_nonneg_right (e i))).2.symm

end QG.Scalar.Binding.PrivateDiagonal
