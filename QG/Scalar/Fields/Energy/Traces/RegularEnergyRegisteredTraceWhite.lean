import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Interchange of the spatial integral with the full white-basis trace. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

variable {Y H : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem registeredTraceWhite_pair_norm_sum_le (b : HilbertBasis ℕ ℝ H)
    (p q : H) (s : Finset ℕ) :
    (∑ i ∈ s, ‖⟪p, b i⟫_ℝ * ⟪q, b i⟫_ℝ‖) ≤ (‖p‖ ^ 2 + ‖q‖ ^ 2) / 2 := by
  have hSquare (v : H) : ∑ i ∈ s, ⟪v, b i⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hSum : HasSum (fun i => ⟪v, b i⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
      simpa only [pow_two, real_inner_comm (b _) v, real_inner_self_eq_norm_sq] using
        b.hasSum_inner_mul_inner v v
    exact (hSum.summable.sum_le_tsum s (fun i _ => sq_nonneg _)).trans_eq hSum.tsum_eq
  calc
    _ ≤ ∑ i ∈ s, (⟪p, b i⟫_ℝ ^ 2 + ⟪q, b i⟫_ℝ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith only [sq_nonneg (|⟪p, b i⟫_ℝ| - |⟪q, b i⟫_ℝ|),
        sq_abs ⟪p, b i⟫_ℝ, sq_abs ⟪q, b i⟫_ℝ]
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (add_le_add (hSquare p) (hSquare q)) (by norm_num)

def registeredTraceWhite_column (b : HilbertBasis ℕ ℝ H) (U : H →L[ℝ] H)
    (p q : H) (i : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ * (⟪p, U (b i)⟫_ℝ * ⟪q, b i⟫_ℝ +
    ⟪p, b i⟫_ℝ * ⟪q, U (b i)⟫_ℝ + ⟪p, U (b i)⟫_ℝ * ⟪q, U (b i)⟫_ℝ)

theorem registeredTraceWhite_norm_sum_le (b : HilbertBasis ℕ ℝ H) (U : H →L[ℝ] H)
    (p q : H) (s : Finset ℕ) :
    (∑ i ∈ s, ‖registeredTraceWhite_column b U p q i‖) ≤
      (1 + 2 * ‖U‖ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2) / 8 := by
  let p' := U.adjoint p
  let q' := U.adjoint q
  have hAdj (v : H) : ‖U.adjoint v‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← adjoint.norm_map U]
    exact pow_le_pow_left₀ (norm_nonneg _) (U.adjoint.le_opNorm _) _
  unfold registeredTraceWhite_column
  calc
    _ ≤ ∑ i ∈ s, (4 : ℝ)⁻¹ * (‖⟪p', b i⟫_ℝ * ⟪q, b i⟫_ℝ‖ +
          ‖⟪p, b i⟫_ℝ * ⟪q', b i⟫_ℝ‖ + ‖⟪p', b i⟫_ℝ * ⟪q', b i⟫_ℝ‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
      have h (v : H) : ⟪v, U (b i)⟫_ℝ = ⟪U.adjoint v, b i⟫_ℝ :=
        (adjoint_inner_left U (b i) v).symm
      rw [h, h]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) (by norm_num)
    _ ≤ (4 : ℝ)⁻¹ * (((‖p'‖ ^ 2 + ‖q‖ ^ 2) / 2) +
          ((‖p‖ ^ 2 + ‖q'‖ ^ 2) / 2) + ((‖p'‖ ^ 2 + ‖q'‖ ^ 2) / 2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (registeredTraceWhite_pair_norm_sum_le b p' q s)
        (registeredTraceWhite_pair_norm_sum_le b p q' s))
        (registeredTraceWhite_pair_norm_sum_le b p' q' s)) (by norm_num)
    _ ≤ _ := by
      have hp : ‖p'‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖p‖ ^ 2 := hAdj p
      have hq : ‖q'‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖q‖ ^ 2 := hAdj q
      nlinarith only [hp, hq]

/-- Passage from the full white series of a spatial summand to the original
Lebesgue integral of its three-term covariance contraction. -/
theorem registeredTraceWhite_integral_sum (b : HilbertBasis ℕ ℝ H) (U : H →L[ℝ] H)
    {a : Y → ℝ} {p q : Y → H} {A : Y → ℝ} {M N : ℝ}
    (ha : AEStronglyMeasurable a μ) (hp : AEStronglyMeasurable p μ)
    (hq : AEStronglyMeasurable q μ) (hA : Integrable A μ)
    (haA : ∀ᵐ y ∂μ, ‖a y‖ ≤ A y)
    (hP : ∀ᵐ y ∂μ, ‖p y‖ ≤ M) (hQ : ∀ᵐ y ∂μ, ‖q y‖ ≤ N) :
    HasSum (fun i => ∫ y, a y * registeredTraceWhite_column b U (p y) (q y) i ∂μ)
      (∫ y, a y * ⟪p y, signedLocalCovariance U (q y)⟫_ℝ ∂μ) := by
  let F (i : ℕ) (y : Y) := a y * registeredTraceWhite_column b U (p y) (q y) i
  let B (y : Y) := A y * ((1 + 2 * ‖U‖ ^ 2) * (M ^ 2 + N ^ 2) / 8)
  have hMeas (i : ℕ) : AEStronglyMeasurable (F i) μ := by
    have hp' (v : H) : AEStronglyMeasurable (fun y => ⟪p y, v⟫_ℝ) μ :=
      hp.inner aestronglyMeasurable_const
    have hq' (v : H) : AEStronglyMeasurable (fun y => ⟪q y, v⟫_ℝ) μ :=
      hq.inner aestronglyMeasurable_const
    exact ha.mul (aestronglyMeasurable_const.mul
      ((((hp' (U (b i))).mul (hq' (b i))).add ((hp' (b i)).mul (hq' (U (b i))))).add
        ((hp' (U (b i))).mul (hq' (U (b i))))))
  have hB : Integrable B μ := hA.mul_const _
  have hSum (s : Finset ℕ) : ∀ᵐ y ∂μ, ∑ i ∈ s, ‖F i y‖ ≤ B y := by
    filter_upwards [haA, hP, hQ] with y hy hpy hqy
    change ∑ i ∈ s, ‖a y * registeredTraceWhite_column b U (p y) (q y) i‖ ≤ _
    simp only [norm_mul, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (registeredTraceWhite_norm_sum_le b U (p y) (q y) s)
      (norm_nonneg _)).trans
    have hR : ‖p y‖ ^ 2 + ‖q y‖ ^ 2 ≤ M ^ 2 + N ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hpy _) (pow_le_pow_left₀ (norm_nonneg _) hqy _)
    exact mul_le_mul hy (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR (by positivity)) (by norm_num)) (by positivity)
      ((norm_nonneg _).trans hy)
  have hInt (i : ℕ) : Integrable (F i) μ :=
    hB.mono' (hMeas i) ((hSum {i}).mono fun y hy => by simpa only [Finset.sum_singleton] using hy)
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ∫ y, F i y ∂μ) atTop _
  have hLim := tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter (Finset ℕ))) (F := fun s y => ∑ i ∈ s, F i y) B
    (.of_forall fun s => by
      have h : (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i :=
        funext fun y => (Finset.sum_apply y s F).symm
      rw [h]
      exact Finset.aestronglyMeasurable_sum s fun i _ => hMeas i)
    (.of_forall fun s => (hSum s).mono fun y hy => (norm_sum_le s _).trans hy) hB
    (.of_forall fun y => (signedLocalCovariance_rankOne_sum b U (p y) (q y)).mul_left (a y))
  simpa only [integral_finsetSum _ fun i _ => hInt i] using hLim

end QG.Scalar.Fields
