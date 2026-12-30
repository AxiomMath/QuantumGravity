import QG.Cutoffs.Blocks
import QG.Oscillator.Comparison
import QG.Geometry.Constraints.Taylor

/-! From the old-site coefficient budgets to a holomorphic symbol.
The coefficients are total Taylor layers, before adding any wall. -/

noncomputable section
open Filter
open scoped Topology NNReal ENNReal
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {n d : ℕ}

def price (d : ℕ) : ℝ := 1 + (d.factorial : ℝ)^d

theorem priceNonneg (d : ℕ) : 0 ≤ price d := by unfold price; positivity

/-- Any sufficiently late visit at these counts on the enclosing shape box yields the
estimates. -/
def PriceTests (q : Approximation.Degrees) (p : ℕ → SymbolPoly n) : Prop :=
  ∀ᶠ i in atTop, ∑ j ∈ q.block i, price j * coeffNorm (p j) ≤ dyadic (i+1)

theorem PriceTests.summable {q : Approximation.Degrees} {p : ℕ → SymbolPoly n}
    (h : PriceTests q p) : Summable (fun d => price d * coeffNorm (p d)) := by
  have hn (j) := mul_nonneg (priceNonneg j) (coeffNorm_nonneg (p j))
  apply (q.summable_blocks hn _).1
  have hs : Summable (fun i => dyadic (i+1)) := by
    simp only [dyadic, pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with i hi
  rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hn j)]

structure Expansion (n : ℕ) where
  layer : ℕ → SymbolPoly n
  degree : ∀ d, ∀ a ∈ layer d, a.2.length = d
  costs : Summable fun d => price d * coeffNorm (layer d)

variable (n) in
abbrev ComplexPoint := Variable n → ℂ

abbrev Tensor (n d : ℕ) :=
  ContinuousMultilinearMap ℂ (fun _ : Fin d => ComplexPoint n) ℂ

def monomialMap (d : ℕ) (l : List (Variable n)) : Tensor n d :=
  if h : l.length = d then
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin d) ℂ).compContinuousLinearMap
      (fun i => ContinuousLinearMap.proj (l.get (Fin.cast h.symm i)))
  else 0

theorem monomialValue {l : List (Variable n)} (h : l.length = d) (z : ComplexPoint n) :
    monomialMap d l (fun _ => z) = (l.map z).prod := by
  subst d
  simp only [monomialMap, ↓reduceDIte, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply, Fin.cast_refl]
  exact (List.prod_ofFn (f := z ∘ l.get)).symm.trans
    (by rw [← List.map_ofFn, List.ofFn_get])

theorem monomialBound (l : List (Variable n)) (d : ℕ) : ‖monomialMap d l‖ ≤ 1 := by
  unfold monomialMap
  split
  · apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
    intro x
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, norm_prod, one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (x i) _
  · simp

def layerMap (d : ℕ) (p : SymbolPoly n) : Tensor n d :=
  (p.map fun a => (a.1 : ℂ) • monomialMap d a.2).sum

theorem layerMapBound (p : SymbolPoly n) : ‖layerMap d p‖ ≤ coeffNorm p := by
  induction p with
  | nil => simp [layerMap, coeffNorm]
  | cons a p ih =>
    change ‖(a.1 : ℂ) • monomialMap d a.2 + layerMap d p‖ ≤ |a.1| + coeffNorm p
    apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (monomialBound _ _)) ih

theorem layerValue (p : SymbolPoly n) (h : ∀ a ∈ p, a.2.length = d) (z : ComplexPoint n) :
    layerMap d p (fun _ => z) = polynomialValue p z := by
  induction p with
  | nil => simp [layerMap, polynomialValue]
  | cons a p ih =>
    change ((a.1 : ℂ) • monomialMap d a.2 + layerMap d p) (fun _ => z) =
      (a.1 : ℂ) * (a.2.map z).prod + polynomialValue p z
    rw [add_apply, smul_apply,
      smul_eq_mul, monomialValue (h a (List.mem_cons_self ..)),
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Any fixed exponential is absorbed, including an extra 2ᵈ from
the repeated half-order ladder estimate. -/
theorem factorialTail (R : ℝ) : ∀ᶠ d : ℕ in atTop, R * 2^d ≤ (d.factorial : ℝ) := by
  have ht := (Real.summable_pow_div_factorial 2).tendsto_atTop_zero.const_mul R
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with d hd
  rw [← mul_div_assoc, div_le_one (by positivity)] at hd
  exact hd

namespace Expansion

variable (P : Expansion n)

def terms : ℕ → SymbolPoly n
  | 0 => []
  | d+1 => terms d ++ P.layer d

def jet (d : ℕ) := P.terms (d+1)

theorem jetDegree (d : ℕ) : ∀ a ∈ P.jet d, a.2.length ≤ d := by
  intro a ha
  induction d with
  | zero =>
    simp only [jet, terms, List.nil_append] at ha
    exact (P.degree _ _ ha).le
  | succ d ih =>
    rw [jet, terms, List.mem_append] at ha
    rcases ha with h | h
    · exact (ih h).trans (Nat.le_succ d)
    · exact (P.degree _ _ h).le

theorem termsValue (d : ℕ) (z : ComplexPoint n) :
    polynomialValue (P.terms d) z = ∑ i ∈ Finset.range d, polynomialValue (P.layer i) z := by
  induction d with
  | zero => simp [terms, polynomialValue]
  | succ d ih => rw [terms, Geometry.polynomialValue_append, ih, Finset.sum_range_succ]

def series : FormalMultilinearSeries ℂ (ComplexPoint n) ℂ := fun d => layerMap d (P.layer d)

theorem diagonal (d : ℕ) (z : ComplexPoint n) :
    P.series d (fun _ => z) = polynomialValue (P.layer d) z :=
  layerValue _ (P.degree d) z

theorem summable (R : ℝ) (hR : 0 ≤ R) : Summable fun d => ‖P.series d‖ * R^d := by
  refine Summable.of_norm_bounded_eventually P.costs ?_
  rw [Nat.cofinite_eq_atTop]
  have ht : Tendsto (fun d : ℕ => (d.factorial : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop R] with d hd
  rw [Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul ((pow_le_pow_left₀ hR hd d).trans (le_add_of_nonneg_left zero_le_one))
    (layerMapBound _) (norm_nonneg _) (priceNonneg _)

theorem analytic : AnalyticOnNhd ℂ P.series.sum Set.univ := by
  have hr : P.series.radius = ⊤ :=
    P.series.radius_eq_top_of_summable_norm fun r => P.summable r r.coe_nonneg
  simpa only [hr, Metric.eball_top] using FormalMultilinearSeries.analyticOnNhd (p := P.series)

theorem uniform (R : ℝ) (hR : 0 < R) :
    TendstoUniformlyOn (fun d => polynomialValue (P.jet d)) P.series.sum
      atTop (Metric.closedBall 0 R) := by
  have h := tendstoUniformlyOn_tsum_nat (f := fun i z => P.series i (fun _ => z))
    (s := Metric.closedBall 0 R) (P.summable R hR.le) (by
      intro d z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      apply ((P.series d).le_opNorm _).trans
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (Metric.tendstoUniformlyOn_iff.mp h ε hε)] with d hd z hz
  rw [jet, termsValue]
  simp_rw [← P.diagonal]
  exact hd z hz

end Expansion
end QG.Cutoffs
