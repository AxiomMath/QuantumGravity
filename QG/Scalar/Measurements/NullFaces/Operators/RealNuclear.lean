import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Real rank-one operator expansions in the given Hilbert norms. -/

noncomputable section

open Filter InnerProductSpace
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def realNuclearBasis (K : Submodule ℝ F) [FiniteDimensional ℝ K]
    (i : Fin (Module.finrank ℝ K)) : F :=
  ((stdOrthonormalBasis ℝ K) i : K)

omit [CompleteSpace F] in
private theorem realNuclearBasis_norm (K : Submodule ℝ F) [FiniteDimensional ℝ K]
    (i : Fin (Module.finrank ℝ K)) : ‖realNuclearBasis K i‖ = 1 :=
  (stdOrthonormalBasis ℝ K).norm_eq_one i

/-- Expand an operator with finite-dimensional range in the target
Hilbert norm. The coefficients in the source are the adjoint images of
the target orthonormal coordinates. -/
private theorem realNuclear_sum_rankOne (K : Submodule ℝ F) [FiniteDimensional ℝ K]
    (B : E →L[ℝ] F) (hB : ∀ x, B x ∈ K) :
    ∑ i, rankOne ℝ (realNuclearBasis K i) (B.adjoint (realNuclearBasis K i)) = B := by
  apply ContinuousLinearMap.ext
  intro x
  let b := stdOrthonormalBasis ℝ K
  let y : K := ⟨B x, hB x⟩
  have h := congrArg K.subtype (b.sum_repr' y)
  rw [map_sum] at h
  simp only [map_smul] at h
  change ∑ i, ⟪b i, y⟫_ℝ • (b i : F) = B x at h
  simp only [sum_apply, rankOne_apply, ContinuousLinearMap.adjoint_inner_left, realNuclearBasis]
  exact h

/-- A sequence of finite-range blocks with a summable rank times norm
bound yields an absolutely summable real rank-one expansion. The
reconstruction holds in operator norm. -/
theorem realNuclearExpansion_of_blocks (T : E →L[ℝ] F) (B : ℕ → E →L[ℝ] F)
    (K : ℕ → Submodule ℝ F) [∀ j, FiniteDimensional ℝ (K j)]
    (hK : ∀ j x, B j x ∈ K j)
    (hMass : Summable (fun j => (Module.finrank ℝ (K j) : ℝ) * ‖B j‖))
    (hT : Tendsto (fun n => ∑ j ∈ Finset.range n, B j) atTop (𝓝 T)) :
    ∃ (u : (Σ j, Fin (Module.finrank ℝ (K j))) → F)
      (v : (Σ j, Fin (Module.finrank ℝ (K j))) → E),
      (∀ i, ‖u i‖ = 1) ∧ Summable (fun i => ‖v i‖) ∧
      (∑' i, ‖v i‖) ≤ ∑' j, (Module.finrank ℝ (K j) : ℝ) * ‖B j‖ ∧
      HasSum (fun i => rankOne ℝ (u i) (v i)) T := by
  let r (j : ℕ) := Module.finrank ℝ (K j)
  let u (i : Σ j, Fin (r j)) := realNuclearBasis (K i.1) i.2
  let v (i : Σ j, Fin (r j)) := (B i.1).adjoint (u i)
  have hu (i : Σ j, Fin (r j)) : ‖u i‖ = 1 := realNuclearBasis_norm _ _
  have hv (i : Σ j, Fin (r j)) : ‖v i‖ ≤ ‖B i.1‖ := by
    have h := (B i.1).adjoint.le_opNorm (u i)
    rwa [ContinuousLinearMap.adjoint.norm_map, hu, mul_one] at h
  have hRow (j : ℕ) : (∑' i : Fin (r j), ‖v ⟨j, i⟩‖) ≤ (r j : ℝ) * ‖B j‖ := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : Fin (r j), ‖B j‖ := Finset.sum_le_sum (fun i _ => hv ⟨j, i⟩)
      _ = _ := by simp
  have hRows : Summable (fun j => ∑' i : Fin (r j), ‖v ⟨j, i⟩‖) :=
    .of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) hRow hMass
  have hs : Summable (fun i => ‖v i‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, hRows⟩
  have hsOp : Summable (fun i => rankOne ℝ (u i) (v i)) :=
    Summable.of_norm (by simpa only [norm_rankOne, hu, one_mul] using hs)
  have hGrouped : HasSum B (∑' i, rankOne ℝ (u i) (v i)) := hsOp.hasSum.sigma fun j => by
    rw [← realNuclear_sum_rankOne (K j) (B j) (hK j)]
    exact hasSum_fintype _
  have hEq := tendsto_nhds_unique hGrouped.tendsto_sum_nat hT
  refine ⟨u, v, hu, hs, ?_, hEq ▸ hsOp.hasSum⟩
  rw [hs.tsum_sigma]
  exact hRows.tsum_le_tsum hRow hMass

/-- Dyadic approximation with ranks at most `C · 2^(3j)` and errors at
most `D · 2^(-5j)`. The target vectors have norm one in the given
target Hilbert space, which may already carry a weighted norm. -/
theorem realNuclearExpansion_of_dyadic_subspaces (T : E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] F) (K : ℕ → Submodule ℝ F)
    [∀ j, FiniteDimensional ℝ (K j)] (C : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hK : ∀ j x, A j x ∈ K j)
    (hRank : ∀ j, Module.finrank ℝ (K j) ≤ C * 8 ^ j)
    (hErr : ∀ j, ‖T - A j‖ ≤ D * ((1 : ℝ) / 32) ^ j) :
    ∃ (r : ℕ → ℕ) (u : (Σ j, Fin (r j)) → F) (v : (Σ j, Fin (r j)) → E),
      r 0 ≤ C ∧ (∀ j, r (j + 1) ≤ 9 * C * 8 ^ j) ∧
      (∀ i, ‖u i‖ = 1) ∧ Summable (fun i => ‖v i‖) ∧
      (∑' i, ‖v i‖) ≤ (C : ℝ) * (‖T‖ + 25 * D) ∧
      HasSum (fun i => rankOne ℝ (u i) (v i)) T := by
  let B : ℕ → E →L[ℝ] F
    | 0 => A 0
    | j + 1 => A (j + 1) - A j
  let V : ℕ → Submodule ℝ F
    | 0 => K 0
    | j + 1 => K (j + 1) ⊔ K j
  let _ (j : ℕ) : FiniteDimensional ℝ (V j) := match j with
    | 0 => inferInstanceAs (FiniteDimensional ℝ (K 0))
    | j + 1 => inferInstanceAs (FiniteDimensional ℝ (K (j + 1) ⊔ K j : Submodule ℝ F))
  have hV (j : ℕ) (x : E) : B j x ∈ V j := by
    cases j with
    | zero => exact hK 0 x
    | succ j =>
      change (A (j + 1) x - A j x) ∈ K (j + 1) ⊔ K j
      exact (K (j + 1) ⊔ K j : Submodule ℝ F).sub_mem (Submodule.mem_sup_left (hK (j + 1) x))
        (Submodule.mem_sup_right (hK j x))
  have hRank₀ : Module.finrank ℝ (V 0) ≤ C := by simpa using hRank 0
  have hRankSucc (j : ℕ) : Module.finrank ℝ (V (j + 1)) ≤ 9 * C * 8 ^ j := by
    calc
      _ ≤ Module.finrank ℝ (K (j + 1)) + Module.finrank ℝ (K j) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ C * 8 ^ (j + 1) + C * 8 ^ j := add_le_add (hRank _) (hRank _)
      _ = _ := by rw [pow_succ]; ring
  have hB₀ : ‖B 0‖ ≤ ‖T‖ + D := by
    change ‖A 0‖ ≤ ‖T‖ + D
    have h := norm_add_le T (A 0 - T)
    rw [add_comm T, sub_add_cancel, norm_sub_rev] at h
    have h0 : ‖T - A 0‖ ≤ D := by simpa using hErr 0
    exact h.trans (add_le_add le_rfl h0)
  have hBSucc (j : ℕ) : ‖B (j + 1)‖ ≤ 2 * D * ((1 : ℝ) / 32) ^ j := by
    have hN := norm_add_le (A (j + 1) - T) (T - A j)
    rw [sub_add_sub_cancel, norm_sub_rev (A (j + 1)) T] at hN
    have hmono : D * ((1 : ℝ) / 32) ^ (j + 1) ≤ D * ((1 : ℝ) / 32) ^ j := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    exact hN.trans (by linarith [(hErr (j + 1)).trans hmono, hErr j])
  let W : ℕ → ℝ
    | 0 => (C : ℝ) * (‖T‖ + D)
    | j + 1 => 18 * (C : ℝ) * D * ((1 : ℝ) / 4) ^ j
  have hW (j : ℕ) : (Module.finrank ℝ (V j) : ℝ) * ‖B j‖ ≤ W j := by
    cases j with
    | zero =>
      exact mul_le_mul (Nat.cast_le.mpr hRank₀) hB₀ (norm_nonneg _) (by positivity)
    | succ j =>
      have hR : (Module.finrank ℝ (V (j + 1)) : ℝ) ≤ ↑(9 * C * 8 ^ j : ℕ) :=
        Nat.cast_le.mpr (hRankSucc j)
      calc
        _ ≤ ↑(9 * C * 8 ^ j : ℕ) * (2 * D * ((1 : ℝ) / 32) ^ j) :=
          mul_le_mul hR (hBSucc j) (norm_nonneg _) (by positivity)
        _ = 18 * (C : ℝ) * D * ((8 : ℝ) ^ j * ((1 : ℝ) / 32) ^ j) := by push_cast; ring
        _ = W (j + 1) := by
          change _ = 18 * (C : ℝ) * D * ((1 : ℝ) / 4) ^ j
          rw [← mul_pow]
          norm_num
  have hWs : Summable W := (summable_nat_add_iff 1).mp
    ((summable_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num)).mul_left
      (18 * (C : ℝ) * D))
  have hWsum : (∑' j, W j) = (C : ℝ) * (‖T‖ + 25 * D) := by
    rw [hWs.tsum_eq_zero_add]
    change (C : ℝ) * (‖T‖ + D) + (∑' j : ℕ, 18 * (C : ℝ) * D * ((1 : ℝ) / 4) ^ j) = _
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hMass : Summable (fun j => (Module.finrank ℝ (V j) : ℝ) * ‖B j‖) :=
    .of_nonneg_of_le (fun _ => by positivity) hW hWs
  have hA : Tendsto A atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 32)
      (by norm_num) (by norm_num)
    apply squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa only [mul_zero] using hPow.const_mul D)
    rw [norm_sub_rev]
    exact hErr j
  have hTelescopes (n : ℕ) : (∑ j ∈ Finset.range (n + 1), B j) = A n := by
    induction n with
    | zero => simp [B]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change A n + (A (n + 1) - A n) = A (n + 1)
      abel
  have hBT : Tendsto (fun n => ∑ j ∈ Finset.range n, B j) atTop (𝓝 T) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [hTelescopes] using hA)
  obtain ⟨u, v, hu, hv, hle, hsum⟩ := realNuclearExpansion_of_blocks T B V hV hMass hBT
  exact ⟨fun j => Module.finrank ℝ (V j), u, v, hRank₀, hRankSucc, hu, hv,
    hle.trans ((hMass.tsum_le_tsum hW hWs).trans_eq hWsum), hsum⟩

/-- Use the actual ranges of the approximating operators as the
finite-dimensional subspaces. -/
theorem realNuclearExpansion_of_dyadic (T : E →L[ℝ] F) (A : ℕ → E →L[ℝ] F)
    [∀ j, FiniteDimensional ℝ (A j).toLinearMap.range] (C : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hRank : ∀ j, Module.finrank ℝ (A j).toLinearMap.range ≤ C * 8 ^ j)
    (hErr : ∀ j, ‖T - A j‖ ≤ D * ((1 : ℝ) / 32) ^ j) :
    ∃ (r : ℕ → ℕ) (u : (Σ j, Fin (r j)) → F) (v : (Σ j, Fin (r j)) → E),
      r 0 ≤ C ∧ (∀ j, r (j + 1) ≤ 9 * C * 8 ^ j) ∧
      (∀ i, ‖u i‖ = 1) ∧ Summable (fun i => ‖v i‖) ∧
      (∑' i, ‖v i‖) ≤ (C : ℝ) * (‖T‖ + 25 * D) ∧
      HasSum (fun i => rankOne ℝ (u i) (v i)) T :=
  realNuclearExpansion_of_dyadic_subspaces T A (fun j => (A j).toLinearMap.range) C hD
    (fun _ x => ⟨x, rfl⟩) hRank hErr

omit [CompleteSpace E] [CompleteSpace F] in
/-- Normalize the source vectors for the scalar contractions. A zero
coefficient uses the zero source vector, and every positive coefficient
has a unit source vector. The total coefficient budget is preserved. -/
theorem realNuclearExpansion_normalize {ι : Type*} {T : E →L[ℝ] F} {u : ι → F} {v : ι → E}
    (hV : Summable (fun i => ‖v i‖)) (hT : HasSum (fun i => rankOne ℝ (u i) (v i)) T) :
    ∃ (s : ι → ℝ) (d : ι → E),
      (∀ i, 0 ≤ s i ∧ ‖d i‖ ≤ 1 ∧ (0 < s i → ‖d i‖ = 1)) ∧
      Summable s ∧ (∑' i, s i) = (∑' i, ‖v i‖) ∧
      HasSum (fun i => s i • rankOne ℝ (u i) (d i)) T ∧
      ∀ x, HasSum (fun i => (s i * ⟪d i, x⟫_ℝ) • u i) (T x) := by
  let s (i : ι) := ‖v i‖
  let d (i : ι) := (s i)⁻¹ • v i
  have hs (i : ι) : 0 ≤ s i := norm_nonneg _
  have hd (i : ι) (hi : s i ≠ 0) : ‖d i‖ = 1 := by
    change ‖(s i)⁻¹ • v i‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs i))]
    exact inv_mul_cancel₀ hi
  have hd₀ (i : ι) (hi : s i = 0) : d i = 0 := by simp [d, hi]
  have hScale (i : ι) : s i • d i = v i := by
    by_cases hi : s i = 0
    · have hz : v i = 0 := norm_eq_zero.mp hi
      simp [hi, hz]
    · change s i • ((s i)⁻¹ • v i) = v i
      rw [smul_smul, mul_inv_cancel₀ hi, one_smul]
  have hEq (i : ι) : s i • rankOne ℝ (u i) (d i) = rankOne ℝ (u i) (v i) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [smul_apply, rankOne_apply, smul_smul]
    rw [← real_inner_smul_left, hScale]
  have hS : HasSum (fun i => s i • rankOne ℝ (u i) (d i)) T := by simpa only [hEq] using hT
  refine ⟨s, d, ?_, hV, rfl, hS, fun x => ?_⟩
  · intro i
    refine ⟨hs i, ?_, fun hp => hd i hp.ne'⟩
    by_cases hi : s i = 0
    · simp [hd₀ i hi]
    · exact (hd i hi).le
  · simpa only [ContinuousLinearMap.apply_apply, smul_apply,
      rankOne_apply, smul_smul] using
      (ContinuousLinearMap.apply ℝ F x).hasSum hS

end QG.Scalar.Laboratory
