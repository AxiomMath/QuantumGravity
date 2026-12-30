import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableBlocks
import QG.Spectral.Core
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Domain preservation for a sum of fixed rows contained in reducing,
mutually orthogonal table blocks. The fixed rows need not reduce the table. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace Topology

namespace QG.Scalar.Binding

variable {H : Hilbert}

private theorem rowRanges_orthogonal (P : ℕ → Op H)
    (hP : ∀ i, IsStarProjection (P i)) (apart : Pairwise (fun i j => P i * P j = 0)) :
    OrthogonalFamily ℂ (fun i => (P i).range) (fun i => (P i).range.subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro i j hij
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  change ⟪P i v, P j w⟫_ℂ = 0
  rw [← (P i).adjoint_inner_right, show (P i).adjoint = P i from (hP i).isSelfAdjoint.star_eq]
  change ⟪v, (P i * P j) w⟫_ℂ = 0
  rw [apart hij, zero_apply, inner_zero_right]

private theorem projection_apply_norm_le {P : Op H} (hP : IsStarProjection P) (v : H.E) :
    ‖P v‖ ≤ ‖v‖ :=
  (P.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hP.norm_le (norm_nonneg v)).trans_eq (one_mul _))

private theorem rowProjection_squares_summable (P : ℕ → Op H)
    (hP : ∀ i, IsStarProjection (P i)) (apart : Pairwise (fun i j => P i * P j = 0))
    (v : H.E) : Summable (fun i => ‖P i v‖ ^ 2) := by
  have hsum (s : Finset ℕ) : IsStarProjection (∑ i ∈ s, P i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using IsStarProjection.zero (Op H)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine (hP i).add ih ?_
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => apart (fun h => hi (h ▸ hj))
  apply summable_of_sum_le (c := ‖v‖ ^ 2) (fun _ => sq_nonneg _)
  intro s
  let vRow (i : ℕ) : (P i).range := ⟨P i v, ⟨v, rfl⟩⟩
  have hs := (rowRanges_orthogonal P hP apart).norm_sum vRow s
  change ‖∑ i ∈ s, P i v‖ ^ 2 = ∑ i ∈ s, ‖P i v‖ ^ 2 at hs
  rw [← hs, ← sum_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (projection_apply_norm_le (hsum s) v) 2

/-- The rowwise estimate on graph inputs gives the whole ambient graph of the
fixed projection. The output is summed in the enclosing orthogonal rows. -/
theorem fixedTableGraph_of_rowBound (A : Spectrum H) (R : Op H) (P E T : ℕ → Op H)
    (hP : ∀ i, IsStarProjection (P i)) (apart : Pairwise (fun i j => P i * P j = 0))
    (below : ∀ i, P i * E i = E i)
    (sumRows : ∀ v, HasSum (fun i => E i v) (R v))
    (reduces : ∀ i v w, Graph A.operator v w → Graph A.operator (P i v) (P i w))
    (blocks : ∀ i v, Graph A.operator (P i v) (T i v))
    {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ i v w, Graph A.operator v w → ‖T i (E i v)‖ ≤ C * ‖P i w‖)
    {v w : H.E} (h : Graph A.operator v w) :
    Graph A.operator (R v) (∑' i, T i (E i v)) := by
  have hbelow (i : ℕ) : P i (E i v) = E i v :=
    congrArg (fun S : Op H => S v) (below i)
  have hgraph (i : ℕ) : Graph A.operator (E i v) (T i (E i v)) := by
    simpa only [hbelow i] using blocks i (E i v)
  have hout (i : ℕ) : P i (T i (E i v)) = T i (E i v) := by
    have hp := reduces i _ _ (hgraph i)
    rw [hbelow i] at hp
    exact graphUnique hp (hgraph i)
  let y (i : ℕ) : (P i).range := ⟨T i (E i v), ⟨_, hout i⟩⟩
  have hsq (i : ℕ) : ‖y i‖ ^ 2 ≤ C ^ 2 * ‖P i w‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (bound i v w h)
  have hs : Summable (fun i => T i (E i v)) :=
    ((rowRanges_orthogonal P hP apart).summable_iff_norm_sq_summable y).mpr
      (((rowProjection_squares_summable P hP apart w).mul_left (C ^ 2)).of_nonneg_of_le
        (fun _ => sq_nonneg _) hsq)
  have hclosed : A.operator.IsClosed := multClosed A freqMeas
  apply graphLimit hclosed (sumRows v) hs.hasSum
  apply Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (graphMem.mpr (A.operator.graph.zero_mem))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact graphMem.mpr (A.operator.graph.add_mem (graphMem.mp (hgraph i)) (graphMem.mp ih))

/-- The fixed projection preserves the domain of the ambient table operator. -/
theorem fixedTableDomain_of_rowBound (A : Spectrum H) (R : Op H) (P E T : ℕ → Op H)
    (hP : ∀ i, IsStarProjection (P i)) (apart : Pairwise (fun i j => P i * P j = 0))
    (below : ∀ i, P i * E i = E i)
    (sumRows : ∀ v, HasSum (fun i => E i v) (R v))
    (reduces : ∀ i v w, Graph A.operator v w → Graph A.operator (P i v) (P i w))
    (blocks : ∀ i v, Graph A.operator (P i v) (T i v))
    {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ i v w, Graph A.operator v w → ‖T i (E i v)‖ ≤ C * ‖P i w‖)
    {v : H.E} (hv : v ∈ A.operator.domain) : R v ∈ A.operator.domain := by
  obtain ⟨w, h⟩ := graphExists.mp hv
  exact (fixedTableGraph_of_rowBound A R P E T hP apart below sumRows reduces blocks hC bound h).choose

/-- A positive spectral window bounds the ambient generator on both sides. -/
theorem tableGraph_norm_bounds_of_window (A : Spectrum H) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    {v w : H.E} (h : Graph A.operator v w) (hwin : A.P (Icc l u) v = v) :
    l * ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ≤ u * ‖v‖ := by
  let := A.finite v
  have hfreq : Integrable (fun e : ℝ => ‖freq e‖ ^ 2) (A.law v) :=
    (A.domain _ freqMeas v).mp h.choose
  have hae : ∀ᵐ e ∂A.law v, e ∈ Icc l u := by
    rw [← hwin, projLaw A measurableSet_Icc]
    exact ae_restrict_mem measurableSet_Icc
  have hconst (k : ℝ) : ∫ _ : ℝ, k ^ 2 ∂A.law v = (k * ‖v‖) ^ 2 := by
    rw [integral_const, lawMass A v, smul_eq_mul, mul_pow, mul_comm]
  constructor
  · apply (sq_le_sq₀ (mul_nonneg hl (norm_nonneg _)) (norm_nonneg _)).mp
    rw [graphNorm A freqMeas h, ← hconst l]
    refine integral_mono_ae (integrable_const _) hfreq ?_
    filter_upwards [hae] with e he
    rw [freq, Complex.norm_real, Real.norm_of_nonneg (hl.trans he.1)]
    exact pow_le_pow_left₀ hl he.1 2
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hl.trans hlu) (norm_nonneg _))).mp
    rw [graphNorm A freqMeas h, ← hconst u]
    refine integral_mono_ae hfreq (integrable_const _) ?_
    filter_upwards [hae] with e he
    rw [freq, Complex.norm_real, Real.norm_of_nonneg (hl.trans he.1)]
    exact pow_le_pow_left₀ (hl.trans he.1) he.2 2

/-- Positive windows with a uniform endpoint ratio give the necessary
relative row bound, including vanishing rows below the starting index. -/
theorem fixedTableRowBound_of_window (A : Spectrum H) (P E T : ℕ → Op H)
    (hP : ∀ i, IsStarProjection (P i)) (hE : ∀ i, IsStarProjection (E i))
    (below : ∀ i, P i * E i = E i)
    (reduces : ∀ i v w, Graph A.operator v w → Graph A.operator (P i v) (P i w))
    (blocks : ∀ i v, Graph A.operator (P i v) (T i v))
    (first : ℕ) (early : ∀ i < first, E i = 0)
    (l u : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (endpoints : ∀ i ≥ first, 0 < l i ∧ l i ≤ u i ∧ u i ≤ C * l i)
    (windows : ∀ i ≥ first, A.P (Icc (l i) (u i)) * P i = P i) :
    ∀ i v w, Graph A.operator v w → ‖T i (E i v)‖ ≤ C * ‖P i w‖ := by
  intro i v w h
  by_cases hi : first ≤ i
  · obtain ⟨hl, hlu, hratio⟩ := endpoints i hi
    have hPE : P i (E i v) = E i v := congrArg (fun S : Op H => S v) (below i)
    have hEP : E i (P i v) = E i v := by
      have hEP' : E i * P i = E i := by
        simpa only [star_mul, (hP i).isSelfAdjoint.star_eq, (hE i).isSelfAdjoint.star_eq] using
          congrArg star (below i)
      exact congrArg (fun S : Op H => S v) hEP'
    have hwindow (z : H.E) : A.P (Icc (l i) (u i)) (P i z) = P i z :=
      congrArg (fun S : Op H => S z) (windows i hi)
    have hwindowE : A.P (Icc (l i) (u i)) (E i v) = E i v := by
      simpa only [hPE] using hwindow (E i v)
    have hblock : Graph A.operator (E i v) (T i (E i v)) := by
      simpa only [hPE] using blocks i (E i v)
    have hu := (tableGraph_norm_bounds_of_window A hl.le hlu hblock hwindowE).2
    have hw := (tableGraph_norm_bounds_of_window A hl.le hlu (reduces i v w h) (hwindow v)).1
    have hproject : ‖E i v‖ ≤ ‖P i v‖ := hEP ▸ projection_apply_norm_le (hE i) (P i v)
    calc
      _ ≤ u i * ‖E i v‖ := hu
      _ ≤ u i * ‖P i v‖ := mul_le_mul_of_nonneg_left hproject (hl.le.trans hlu)
      _ ≤ (C * l i) * ‖P i v‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _ ≤ C * ‖P i w‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hC
  · simpa only [early i (Nat.lt_of_not_ge hi), zero_apply, map_zero, norm_zero] using
      (mul_nonneg hC (norm_nonneg (P i w)))

open QG.Canonical.BindingRanges (scale)

/-- The canonical fourth-power windows have endpoint ratio at most eight
from row sixteen onwards. -/
theorem fixedTable_canonical_window_endpoints {m : ℕ} (hm : 16 ≤ m) :
    let l := scale m - 8 * (scale m) ^ (3 / 4 : ℝ)
    let u := 4 * scale m
    0 < l ∧ l ≤ u ∧ u ≤ 8 * l := by
  have hrpow : (scale m) ^ (3 / 4 : ℝ) = (m : ℝ) ^ 3 := by
    rw [scale, ← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg m),
      show (↑(4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  have hm16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hmargin : 16 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm (16 : ℝ)]
    exact mul_le_mul_of_nonneg_left hm16 (by positivity)
  dsimp only
  rw [hrpow, scale]
  have hpow := pow_pos hm0 4
  have hcube := pow_nonneg hm0.le 3
  exact ⟨by linarith, by linarith, by linarith⟩

end QG.Scalar.Binding
