import QG.Scalar.Integration.LocalTests.RegisteredHitProduct

/-! A uniform error estimate on a finite orthogonal sum of occupation subspaces. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

set_option autoImplicit false

/-- A uniform summand bound with the finite cardinality allowance extends to
the closure of the orthogonal sum. -/
theorem hitSum_bound {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (K : ι → Submodule ℂ E)
    (ho : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, ⟪x, y⟫_ℂ = 0)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i, ∀ x ∈ K i, ‖A x‖ ≤ ε / ((Fintype.card ι : ℝ) + 1) * ‖x‖) :
    ∀ x ∈ (⨆ i, K i).topologicalClosure, ‖A x‖ ≤ ε * ‖x‖ := by
  let c : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
  have hDenom : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hc : 0 ≤ c := div_nonneg he hDenom.le
  have hBudget : (Fintype.card ι : ℝ) * c ≤ ε := by
    calc
      _ ≤ ((Fintype.card ι : ℝ) + 1) * c :=
        mul_le_mul_of_nonneg_right (by linarith) hc
      _ = ε := by
        dsimp only [c]
        rw [mul_comm, div_mul_cancel₀ _ hDenom.ne']
  have hOrth : OrthogonalFamily ℂ (fun i => K i) (fun i => (K i).subtypeₗᵢ) :=
    fun i j hij x y => ho i j hij x x.property y y.property
  intro x hx
  change x ∈ closure (↑(⨆ i, K i) : Set E) at hx
  refine closure_minimal (t := {y : E | ‖A y‖ ≤ ε * ‖y‖}) ?_
    (isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)) hx
  intro y hy
  change y ∈ (⨆ i, K i) at hy
  have hy' : y ∈ ⨆ i ∈ (Finset.univ : Finset ι), K i := by
    simpa only [Finset.mem_univ, iSup_pos] using hy
  obtain ⟨u, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum K y).mp hy'
  let t : E := ∑ i, (u i : E)
  change ‖A t‖ ≤ ε * ‖t‖
  have hNorm : ‖t‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := hOrth.norm_sum u Finset.univ
  have hPart (i : ι) : ‖u i‖ ≤ ‖t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hNorm]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  calc
    ‖A t‖ ≤ ∑ i, ‖A (u i : E)‖ := by
      change ‖A (∑ i, (u i : E))‖ ≤ _
      rw [map_sum]
      exact norm_sum_le _ _
    _ ≤ ∑ _i : ι, c * ‖t‖ :=
      Finset.sum_le_sum fun i _ =>
        (h i (u i) (u i).property).trans (mul_le_mul_of_nonneg_left (hPart i) hc)
    _ = ((Fintype.card ι : ℝ) * c) * ‖t‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ε * ‖t‖ := mul_le_mul_of_nonneg_right hBudget (norm_nonneg _)

end QG.Scalar.Integration.RegisteredNearby
