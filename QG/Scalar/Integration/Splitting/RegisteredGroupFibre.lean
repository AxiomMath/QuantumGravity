import QG.Scalar.Scattering.PhaseSpace.MomentumDisintegration
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Spatial disintegration of a row between distinct fibres and strong decay
for an output fibre of finite dimension. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open ContinuousLinearMap

variable {X E F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem group_compLp_indicator [NormedSpace ℂ E] [NormedSpace ℂ F]
    (A : E →L[ℂ] F) {B : Set X} (hB : MeasurableSet B) (u : Lp E 2 μ) :
    A.compLpL 2 μ (indicatorL2 hB u) = indicatorL2 hB (A.compLpL 2 μ u) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (indicatorL2 hB u), A.coeFn_compLpL u,
    indicatorL2_ae hB u, indicatorL2_ae hB (A.compLpL 2 μ u)] with p hp hAu hi hj
  rw [hp, hi, hj]
  by_cases h : p ∈ B <;> simp [h, hAu]

variable [SigmaFinite μ] [CompleteSpace E] [CompleteSpace F]

/-- An operator intertwining base indicators acts pointwise almost everywhere
by a field of operators with the same uniform norm bound. -/
theorem group_disintegrate [NormedSpace ℂ E] [NormedSpace ℂ F]
    [SeparableSpace E] [SeparableSpace F]
    (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ (B : Set X) (hB : MeasurableSet B) u,
      T (indicatorL2 hB u) = indicatorL2 hB (T u)) :
    ∃ L : X → E →L[ℂ] F, (∀ p, ‖L p‖ ≤ ‖T‖) ∧
      ∀ u : Lp E 2 μ, T u =ᵐ[μ] fun p => L p (u p) := by
  let : MeasurableSpace (E × F) := borel (E × F)
  let : BorelSpace (E × F) := ⟨rfl⟩
  let : NormedSpace ℚ (E × F) := NormedSpace.restrictScalars ℚ ℂ (E × F)
  let first := fst ℂ E F
  let second := snd ℂ E F
  let left := inl ℂ E F
  let right := inr ℂ E F
  let S := (right.compLpL 2 μ).comp (T.comp (first.compLpL 2 μ))
  have hS (B : Set X) (hB : MeasurableSet B) (u : Lp (E × F) 2 μ) :
      S (indicatorL2 hB u) = indicatorL2 hB (S u) := by
    simp only [S, comp_apply, group_compLp_indicator, hT B hB]
  have hSnorm : ‖S‖ ≤ ‖T‖ := by
    have hFirst := (norm_compLpL_le (p := 2) (μ := μ) first).trans (norm_fst_le ℂ E F)
    have hRight := (norm_compLpL_le (p := 2) (μ := μ) right).trans (norm_inr_le_one ℂ E F)
    apply opNorm_le_bound _ (norm_nonneg T)
    intro u
    calc
      ‖S u‖ ≤ ‖right.compLpL 2 μ‖ * ‖T (first.compLpL 2 μ u)‖ :=
        (right.compLpL 2 μ).le_opNorm _
      _ ≤ 1 * (‖T‖ * (1 * ‖u‖)) := by
        have hIn := ((first.compLpL 2 μ).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hFirst (norm_nonneg u))
        exact mul_le_mul hRight ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hIn (norm_nonneg T))) (norm_nonneg _) zero_le_one
      _ = ‖T‖ * ‖u‖ := by simp
  obtain ⟨D, hDnorm, _, hD⟩ := Scattering.exists_momentum_disintegration S hS
  let L (p : X) := second.comp ((D p).comp left)
  refine ⟨L, fun p => ?_, fun u => ?_⟩
  · apply opNorm_le_bound _ (norm_nonneg T)
    intro v
    have hSecond : ‖second‖ ≤ 1 := norm_snd_le ℂ E F
    have hLeft : ‖left‖ ≤ 1 := norm_inl_le_one ℂ E F
    have hD' := (hDnorm p).trans hSnorm
    have hIn := (left.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLeft (norm_nonneg v))
    calc
      ‖L p v‖ ≤ ‖second‖ * ‖D p (left v)‖ := second.le_opNorm _
      _ ≤ 1 * (‖T‖ * (1 * ‖v‖)) :=
        mul_le_mul hSecond (((D p).le_opNorm _).trans
          (mul_le_mul hD' hIn (norm_nonneg _) (norm_nonneg T))) (norm_nonneg _) zero_le_one
      _ = ‖T‖ * ‖v‖ := by simp
  · have hFirst : first.compLpL 2 μ (left.compLpL 2 μ u) = u := by
      apply Lp.ext
      filter_upwards [first.coeFn_compLpL (left.compLpL 2 μ u), left.coeFn_compLpL u]
        with p hp hu
      exact hp.trans (congrArg first hu)
    filter_upwards [hD (left.compLpL 2 μ u), left.coeFn_compLpL u,
      right.coeFn_compLpL (T u)] with p hp hu hv
    change (right.compLpL 2 μ (T (first.compLpL 2 μ (left.compLpL 2 μ u)))) p =
      D p ((left.compLpL 2 μ u) p) at hp
    rw [hFirst, hv, hu] at hp
    exact congrArg second hp

/-- Fibrewise weak decay yields strong L² decay after an indicator-intertwining
operator with a finite-dimensional output fibre and an L² majorant. -/
theorem group_finite_decay [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    [SeparableSpace E] [SeparableSpace F] [FiniteDimensional ℂ F]
    (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ (B : Set X) (hB : MeasurableSet B) u,
      T (indicatorL2 hB u) = indicatorL2 hB (T u))
    (w : ℕ → Lp E 2 μ) (V : Lp E 2 μ)
    (h : ∀ᵐ p ∂μ, (∀ n, ‖w n p‖ ≤ ‖V p‖) ∧
      ∀ v : E, Tendsto (fun n => ⟪v, w n p⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => T (w n)) atTop (𝓝 0) := by
  obtain ⟨L, hLnorm, hL⟩ := group_disintegrate T hT
  let y (n : ℕ) := T (w n)
  have hpoint : ∀ᵐ p ∂μ, Tendsto (fun n => y n p) atTop (𝓝 0) ∧
      ∀ n, ‖y n p‖ ≤ ‖T‖ * ‖V p‖ := by
    filter_upwards [h, ae_all_iff.mpr (fun n => hL (w n))] with p hp heq
    let B := stdOrthonormalBasis ℂ F
    have hcoeff (i : Fin (Module.finrank ℂ F)) :
        Tendsto (fun n => ⟪B i, y n p⟫_ℂ) atTop (𝓝 0) := by
      refine (hp.2 ((L p).adjoint (B i))).congr fun n => ?_
      rw [show y n p = L p (w n p) from heq n, adjoint_inner_left]
    constructor
    · have hsum := tendsto_finsetSum Finset.univ fun i _ =>
        (hcoeff i).smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => B i) atTop (𝓝 (B i)))
      simpa only [zero_smul, Finset.sum_const_zero, B.sum_repr'] using hsum
    · intro n
      rw [show y n p = L p (w n p) from heq n]
      exact ((L p).le_opNorm _).trans (mul_le_mul (hLnorm p) (hp.1 n)
        (norm_nonneg _) (norm_nonneg T))
  have hInt : Integrable (fun p => (‖T‖ * ‖V p‖) ^ 2) μ := by
    simp only [mul_pow]
    exact ((Lp.memLp V).integrable_norm_pow (by norm_num)).const_mul _
  have hbound (n : ℕ) : ∀ᵐ p ∂μ, ‖‖y n p‖ ^ 2‖ ≤ (‖T‖ * ‖V p‖) ^ 2 := by
    filter_upwards [hpoint] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp.2 n) 2
  have hzero : ∀ᵐ p ∂μ, Tendsto (fun n => ‖y n p‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hpoint] with p hp
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hp.1.norm.pow 2
  have hsq (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
    exact integral_congr_ae (Eventually.of_forall fun p =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (u p)).symm)
  have hlim := tendsto_integral_of_dominated_convergence _
    (fun n => (Lp.aestronglyMeasurable (y n)).norm.pow 2) hInt hbound hzero
  have hy : Tendsto (fun n => ‖y n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hsq]
    simpa only [Pi.pow_apply, integral_zero] using hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hy.sqrt


end QG.Scalar.Integration.RegisteredSplitting
