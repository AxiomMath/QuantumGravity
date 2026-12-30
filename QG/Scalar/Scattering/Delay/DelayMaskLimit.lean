import QG.Canonical.RadialDelay
import Mathlib.Algebra.Order.Chebyshev

/-! Passing from pairwise position localization to the canonical finite-count mask. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay

/-- The unordered pairs in the canonical position mask, indexed in increasing order. -/
abbrev delayClosePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

def positionLeg {n : ℕ} (z : Position n) (i : Fin n) : Space3 :=
  WithLp.toLp 2 fun a => z.ofLp (i, a)

/-- The single factor of the frozen position mask for an ordered pair of legs. -/
def delayPairWeight (c : Constants) (g : Bump) {n : ℕ} (D : ℝ)
    (p : Fin n × Fin n) (z : Position n) : ℝ :=
  g.g ((2 * Real.pi / (c.length * D)) • (positionLeg z p.1 - positionLeg z p.2))

theorem continuous_delayPairWeight (c : Constants) (g : Bump) {n : ℕ} (D : ℝ)
    (p : Fin n × Fin n) : Continuous (delayPairWeight c g D p) := by
  have h (i : Fin n) : Continuous (fun z : Position n => positionLeg z i) := by
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (continuous_apply (i, a)).comp (PiLp.continuous_ofLp 2 _))
  exact g.g.continuous.comp (((h p.1).sub (h p.2)).const_smul
    (2 * Real.pi / (c.length * D)))

private theorem closeWeight_formula (c : Constants) (g : Bump) {n : ℕ} (D : ℝ)
    (z : Position n) :
    closeWeight c g D z = 1 - ∏ p ∈ delayClosePairs n, (1 - delayPairWeight c g D p z) :=
  rfl

private theorem continuous_closeWeight (c : Constants) (g : Bump) {n : ℕ} (D : ℝ) :
    Continuous (closeWeight c g (n := n) D) := by
  change Continuous (fun z : Position n => 1 - ∏ p ∈ delayClosePairs n,
    (1 - delayPairWeight c g D p z))
  exact continuous_const.sub
    (continuous_finsetProd _ fun p _ => continuous_const.sub (continuous_delayPairWeight c g D p))

private theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : ∏ j ∈ s, (1 - f j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hf j).2)
        (fun j _ => sub_le_self _ (hf j).1)
    have hfp := mul_le_of_le_one_right (hf i).1 hp
    nlinarith only [hfp, ih]

/-- A pointwise square bound for the actual (n)-body close-position mask.
The prefactor is the number of unordered pairs. -/
theorem closeWeight_sq_le_sum_pairWeight_sq (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) (z : Position n) :
    closeWeight c g D z ^ 2 ≤
      ((delayClosePairs n).card : ℝ) * ∑ p ∈ delayClosePairs n, delayPairWeight c g D p z ^ 2 := by
  have hg (p : Fin n × Fin n) : delayPairWeight c g D p z ∈ Icc (0 : ℝ) 1 :=
    g.bounds _
  rw [closeWeight_formula]
  have hpos : 0 ≤ 1 - ∏ p ∈ delayClosePairs n, (1 - delayPairWeight c g D p z) :=
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun p _ => sub_nonneg.mpr (hg p).2)
      (fun p _ => sub_le_self _ (hg p).1))
  exact (pow_le_pow_left₀ hpos (one_sub_prod_le_sum _ hg) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := delayClosePairs n) (f := fun p => delayPairWeight c g D p z))

/-- Pairwise squared position decay implies decay with the exact finite-count mask,
on the frozen sector space and its Lebesgue measure. -/
theorem closeWeight_normSq_tendsto_of_pairs (c : Constants) (g : Bump) {n : ℕ}
    (D : ℝ) {ψ : ℝ → Position n → ℂ} (hψ : ∀ t, MemLp (ψ t) 2 volume)
    (hpairs : ∀ p : Fin n × Fin n, p.1 < p.2 →
      Tendsto (fun t => ∫ z, ‖(delayPairWeight c g D p z : ℂ) * ψ t z‖ ^ 2)
        (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∫ z, ‖(closeWeight c g D z : ℂ) * ψ t z‖ ^ 2)
      (cocompact ℝ) (𝓝 0) := by
  let s := delayClosePairs n
  let a (p : Fin n × Fin n) (t : ℝ) (z : Position n) :=
    ‖(delayPairWeight c g D p z : ℂ) * ψ t z‖ ^ 2
  let b (t : ℝ) (z : Position n) := ‖(closeWeight c g D z : ℂ) * ψ t z‖ ^ 2
  have ha (p t) : Integrable (a p t) := by
    refine ((hψ t).integrable_norm_pow (by norm_num)).mono
      (((Complex.continuous_ofReal.comp (continuous_delayPairWeight c g D p)).aestronglyMeasurable.mul
        (hψ t).aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun z => ?_)
    have hg : delayPairWeight c g D p z ∈ Icc (0 : ℝ) 1 := g.bounds _
    change ‖a p t z‖ ≤ ‖‖ψ t z‖ ^ 2‖
    dsimp only [a]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hg.1]
    exact pow_le_pow_left₀ (mul_nonneg hg.1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hg.2) 2
  have hbound (t z) : b t z ≤ (s.card : ℝ) * ∑ p ∈ s, a p t z := by
    dsimp only [a, b]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (closeWeight_sq_le_sum_pairWeight_sq c g D z)
      (sq_nonneg _)
  have hb (t) : Integrable (b t) := by
    refine ((integrable_finsetSum s fun p _ => ha p t).const_mul (s.card : ℝ)).mono
      (((Complex.continuous_ofReal.comp (continuous_closeWeight c g D)).aestronglyMeasurable.mul
        (hψ t).aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ b t z from sq_nonneg _), Real.norm_eq_abs]
    exact (hbound t z).trans (le_abs_self _)
  have hint (t) : (∫ z, b t z) ≤ (s.card : ℝ) * ∑ p ∈ s, ∫ z, a p t z := by
    rw [← integral_finsetSum s (fun p _ => ha p t), ← integral_const_mul]
    exact integral_mono (hb t) ((integrable_finsetSum s fun p _ => ha p t).const_mul _)
      (hbound t)
  have hsum : Tendsto (fun t => (s.card : ℝ) * ∑ p ∈ s, ∫ z, a p t z)
      (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_finsetSum s fun p hp => hpairs p (Finset.mem_filter.mp hp).2
    simpa only [Finset.sum_const_zero, mul_zero] using h.const_mul (s.card : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun t => integral_nonneg fun _ => sq_nonneg _) hint


end QG.Scalar.Scattering
