import QG.Scalar.Measurements.NullFaces.Operators.RealNuclear
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Nuclear columns are square summable and their tails under exhausting
orthogonal projections converge to zero in the Hilbert–Schmidt norm. -/

noncomputable section
open Filter Submodule
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 550000 in
/-- A real nuclear expansion controls the square sum of the columns in a full
orthonormal basis, with the same mass bound as the expansion. -/
theorem faceGreen_sq_columns_of_nuclear {α κ : Type*} (T : V →L[ℝ] E)
    (b : HilbertBasis κ ℝ V) (u : α → E) (v : α → V)
    (hu : ∀ i, ‖u i‖ = 1) (hv : Summable fun i => ‖v i‖)
    (hT : HasSum (fun i => InnerProductSpace.rankOne ℝ (u i) (v i)) T) :
    Summable (fun k => ‖T (b k)‖ ^ 2) ∧
      (∑' k, ‖T (b k)‖ ^ 2) ≤ (∑' i, ‖v i‖)^2 := by
  let B : ℝ := ∑' i, ‖v i‖
  have hFin (s : Finset κ) : (∑ k ∈ s, ‖T (b k)‖ ^ 2) ≤ B^2 := by
    let L : (V →L[ℝ] E) →L[ℝ] PiLp 2 (fun _ : s => E) :=
      ⟨{ toFun := fun A => WithLp.toLp 2 (fun k : s => A (b k))
         map_add' := by intro A A'; rfl
         map_smul' := by intro a A; rfl },
        by
          change Continuous (fun A : V →L[ℝ] E => WithLp.toLp 2 (fun k : s => A (b k)))
          have hEval : Continuous (fun (A : V →L[ℝ] E) (k : s) => A (b k)) :=
            continuous_pi fun k => (ContinuousLinearMap.apply ℝ E (b k)).continuous
          exact (PiLp.continuous_toLp 2 (fun _ : s => E)).comp hEval⟩
    have hL (A : V →L[ℝ] E) : ‖L A‖^2 = ∑ k : s, ‖A (b k)‖^2 := by
      change ‖WithLp.toLp 2 (fun k : s => A (b k))‖^2 = _
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hRow (i : α) : ‖L (InnerProductSpace.rankOne ℝ (u i) (v i))‖ ≤ ‖v i‖ := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      rw [hL]
      simp only [InnerProductSpace.rankOne_apply, norm_smul, hu, mul_one]
      rw [Finset.sum_coe_sort (f := fun k => ‖⟪v i,b k⟫_ℝ‖ ^ 2)]
      simpa only [real_inner_comm (v i)] using b.orthonormal.sum_inner_products_le (s := s) (v i)
    have hSum := hT.mapL L
    have hNorm : ‖L T‖ ≤ B := by
      rw [← hSum.tsum_eq]
      exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRow hv)).trans
        ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRow hv).tsum_le_tsum hRow hv)
    have hs := pow_le_pow_left₀ (norm_nonneg (L T)) hNorm 2
    rwa [hL, Finset.sum_coe_sort (f := fun k => ‖T (b k)‖ ^ 2)] at hs
  have hs := summable_of_sum_le (fun k => sq_nonneg (‖T (b k)‖)) hFin
  exact ⟨hs, tsum_le_of_sum_le' (sq_nonneg _) hFin⟩

/-- Strongly vanishing orthogonal projections extinguish the squared columns
of a fixed Hilbert–Schmidt map. The summability and eventual estimates use
all basis columns, so the bound applies to every finite unused family. -/
theorem faceGreen_sq_columns_tail {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {κ : Type*} (b : HilbertBasis κ ℝ V) (T : V → G) (U : ℕ → Submodule ℂ G)
    [∀ n, (U n).HasOrthogonalProjection]
    (hStrong : ∀ k, Tendsto (fun n => (U n).starProjection (T (b k))) atTop (𝓝 0))
    (hs : Summable fun k => ‖T (b k)‖^2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Summable (fun k => ‖(U n).starProjection (T (b k))‖^2) ∧
        (∑' k, ‖(U n).starProjection (T (b k))‖^2) ≤ ε^2 := by
  have hDom (n : ℕ) (k : κ) : ‖(U n).starProjection (T (b k))‖^2 ≤ ‖T (b k)‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((U n).norm_starProjection_apply_le _) 2
  have hLimit : Tendsto (fun n : ℕ => ∑' k, ‖(U n).starProjection (T (b k))‖^2) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence (f := fun n k => ‖(U n).starProjection (T (b k))‖^2)
        (g := fun _ => (0 : ℝ)) hs (fun k => by simpa using (hStrong k).norm.pow 2)
        (Eventually.of_forall fun n k => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom n k)
  filter_upwards [hLimit.eventually_lt_const (sq_pos_of_pos hε)] with n hn
  exact ⟨Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hDom n) hs, hn.le⟩

attribute [local instance] InnerProductSpace.complexToReal

/-- Localizing only the low-frequency part of the real weight is sufficient.
Every unused projection below the low-frequency cut sees the same columns
of the full weight and of the low-frequency localization. -/
theorem faceGreen_sq_columns_tail_of_localization
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {κ α : Type*} (b : HilbertBasis κ ℝ V)
    (Low : Submodule ℂ G) [Low.HasOrthogonalProjection]
    (U : ℕ → Submodule ℂ G) [∀ n, (U n).HasOrthogonalProjection] (hLow : ∀ n, U n ≤ Low)
    (C : V →L[ℝ] G) (u : α → G) (v : α → V)
    (hu : ∀ i, ‖u i‖ = 1) (hv : Summable fun i => ‖v i‖)
    (hNuclear : HasSum (fun i => InnerProductSpace.rankOne ℝ (u i) (v i))
      ((Low.starProjection.restrictScalars ℝ).comp C))
    (hStrong : ∀ x : Low, Tendsto (fun n => (U n).starProjection x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Summable (fun k => ‖(U n).starProjection (C (b k))‖^2) ∧
        (∑' k, ‖(U n).starProjection (C (b k))‖^2) ≤ ε^2 := by
  let T := (Low.starProjection.restrictScalars ℝ).comp C
  have hs := (faceGreen_sq_columns_of_nuclear T b u v hu hv hNuclear).1
  have hPoint (n : ℕ) (k : κ) : (U n).starProjection (T (b k)) = (U n).starProjection (C (b k)) := by
    change (U n).starProjection (Low.starProjection (C (b k))) = _
    exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le (hLow n)) _
  have hStrong' (k : κ) : Tendsto (fun n => (U n).starProjection (T (b k))) atTop (𝓝 0) :=
    hStrong (Low.orthogonalProjectionOnto (C (b k)))
  simpa only [hPoint] using faceGreen_sq_columns_tail b T U hStrong' hs hε

/-- If the retained subspaces exhaust the low space, the remaining low
projections vanish strongly. This uses the ambient orthogonal projections. -/
theorem faceGreen_unusedProjection_tendsto {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (Low : Submodule ℂ G)
    [Low.HasOrthogonalProjection] (X : ℕ → Submodule ℂ G)
    [∀ n, (X n).HasOrthogonalProjection] [∀ n, (Low ⊓ (X n)ᗮ).HasOrthogonalProjection]
    (hX : Monotone X) (hLow : (⨆ n, X n).topologicalClosure = Low) (x : Low) :
    Tendsto (fun n => (Low ⊓ (X n)ᗮ).starProjection x) atTop (𝓝 0) := by
  have hLim := starProjection_tendsto_closure_iSup X hX (x : G)
  have hx : (x : G) ∈ (⨆ n, X n).topologicalClosure := by simpa only [hLow] using x.2
  have hFixed := (starProjection_eq_self_iff.mpr hx)
  rw [hFixed] at hLim
  have hDiff : Tendsto (fun n => (x : G) - (X n).starProjection x) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (x : G))).sub hLim
  apply hDiff.congr
  intro n
  symm
  apply (Low ⊓ (X n)ᗮ).eq_starProjection_of_mem_orthogonal
  · have hIncl : X n ≤ Low := by
      rw [← hLow]
      exact (le_iSup X n).trans (⨆ i, X i).le_topologicalClosure
    exact ⟨Low.sub_mem x.2 (hIncl ((X n).orthogonalProjectionOnto x).property),
      (X n).sub_starProjection_mem_orthogonal _⟩
  · rw [sub_sub_cancel]
    apply (mem_orthogonal' _ _).mpr
    intro y hy
    exact (X n).inner_right_of_mem_orthogonal ((X n).orthogonalProjectionOnto x).property hy.2

end QG.Scalar.Laboratory
