import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceMonomial
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! The coefficient expansion in the weighted harmonic L¹ source space. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι]

private def sourceTaylorWord (s : ℕ) (a : TaylorWord ι → ℝ) (n : ℕ) (w : Fin (n + 1) → ι) :
    (ι → HarmonicLp 1) [×(n+1)]→L[ℂ] HarmonicLp 1 :=
  (a ⟨n, w⟩ : ℂ) • (sourceMonomial s n).compContinuousLinearMap (fun i => ContinuousLinearMap.proj (w i))

private theorem norm_sourceTaylorWord_le (s : ℕ) (a : TaylorWord ι → ℝ) (n : ℕ) (w : Fin (n + 1) → ι) :
    ‖sourceTaylorWord s a n w‖ ≤ ‖a ⟨n, w⟩‖ * (normalizedProductConstant s).toReal ^ n := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro f
  change ‖(a ⟨n, w⟩ : ℂ) • sourceMonomial s n (fun i => f i (w i))‖ ≤ _
  rw [norm_smul, Complex.norm_real, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((sourceMonomial s n).le_opNorm _).trans ?_
  exact mul_le_mul (norm_sourceMonomial_le s n)
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (f i) (w i)))
    (by positivity) (by positivity)

/-- The positive-degree Fourier coefficient expansion is a formal
multilinear series with values in the original weighted harmonic space. -/
def sourceTaylorExpansion (s : ℕ) (a : TaylorWord ι → ℝ) :
    FormalMultilinearSeries ℂ (ι → HarmonicLp 1) (HarmonicLp 1)
  | 0 => 0
  | n + 1 => ∑ w : Fin (n + 1) → ι, sourceTaylorWord s a n w

theorem norm_sourceTaylorExpansion_succ_le (s : ℕ) (a : TaylorWord ι → ℝ) (n : ℕ) (B : ℝ)
    (hB : ∀ w : Fin (n + 1) → ι, ‖a ⟨n,w⟩‖ ≤ B) :
    ‖sourceTaylorExpansion s a (n + 1)‖ ≤
      (Fintype.card ι : ℝ) ^ (n + 1) * (B * (normalizedProductConstant s).toReal ^ n) := by
  unfold sourceTaylorExpansion
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ =>
    (norm_sourceTaylorWord_le s a n w).trans (mul_le_mul_of_nonneg_right (hB w) (by positivity))).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- A summable coordinate majorant gives a convergence radius for the
analytic substitution on weighted sources. -/
theorem le_radius_sourceTaylorExpansion (s : ℕ) (a : TaylorWord ι → ℝ) (B : ℕ → ℝ) {r : ℝ≥0}
    (hB : ∀ n (w : Fin (n + 1) → ι), ‖a ⟨n, w⟩‖ ≤ B n)
    (hS : Summable (fun n => B n * ((Fintype.card ι : ℝ) * (normalizedProductConstant s).toReal * (r : ℝ)) ^ n)) :
    (r : ℝ≥0∞) ≤ (sourceTaylorExpansion s a).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  rw [← summable_nat_add_iff 1]
  let N := (Fintype.card ι : ℝ)
  let C := (normalizedProductConstant s).toReal
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hS.mul_left (N * (r : ℝ)))
  intro n
  calc
    _ ≤ N ^ (n + 1) * (B n * C ^ n) * (r : ℝ) ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (norm_sourceTaylorExpansion_succ_le s a n (B n) (hB n)) (by positivity)
    _ = _ := by rw [pow_succ, pow_succ, mul_pow, mul_pow]; ring

private theorem sourceDensity_tsum {σ : Type*} [Countable σ] (s : ℕ) {f : σ → HarmonicLp 1}
    (hf : (∑' i, ‖f i‖ₑ) ≠ ∞) (l : ℤ) :
    sourceDensity s (∑' i, f i) l =ᵐ[volume] fun k => ∑' i, sourceDensity s (f i) l k := by
  let E := lp.evalCLM ℂ (fun _ : ℤ => Lp ℂ 1 (volume : Measure Space3)) 1 l
  have hs : Summable f := (tsum_enorm_ne_top_iff_summable_norm.mp hf).of_norm
  have hE : (∑' i, f i) l = ∑' i, f i l := E.hasSum hs.hasSum |>.tsum_eq.symm
  have hn : (∑' i, ‖f i l‖ₑ) ≠ ∞ := ne_top_of_le_ne_top hf
    (ENNReal.tsum_le_tsum fun i => enorm_le_iff_norm_le.mpr (lp.norm_apply_le_norm one_ne_zero (f i) l))
  filter_upwards [Lp.coeFn_tsum hn] with k hk
  simp only [sourceDensity, hE, hk, ← tsum_mul_left]

omit [Fintype ι] in
private theorem sourceDensity_sourceTaylorWord (s : ℕ) (a : TaylorWord ι → ℝ) (f : ι → HarmonicLp 1)
    (w : TaylorWord ι) (l : ℤ) : sourceDensity s (sourceTaylorWord s a w.1 w.2 (fun _ => f)) l =ᵐ[volume]
      modeTaylorTerm a (fun i => sourceDensity s (f i)) w l := by
  change sourceDensity s ((a w : ℂ) • sourceMonomial s w.1 (fun i => f (w.2 i))) l =ᵐ[volume] _
  filter_upwards [sourceDensity_smul s (a w : ℂ) (sourceMonomial s w.1 (fun i => f (w.2 i))) l,
    sourceDensity_sourceMonomial s w.1 (fun i => f (w.2 i)) l] with k h₀ h₁
  simp only [h₀, Pi.smul_apply, smul_eq_mul, h₁, modeTaylorTerm]

omit [Fintype ι] in
private theorem sourceTaylorWord_apply_enorm_le (s : ℕ) (a : TaylorWord ι → ℝ) (f : ι → HarmonicLp 1)
    (w : TaylorWord ι) : ‖sourceTaylorWord s a w.1 w.2 (fun _ => f)‖ₑ ≤
      modeTaylorMajorant s a (fun i => sourceDensity s (f i)) w := by
  rw [← modeSourceNorm_sourceDensity (p := 1) s]
  rw [modeSourceNorm_congr_ae (sourceDensity_sourceTaylorWord s a f w)]
  unfold modeTaylorTerm modeTaylorMajorant
  rw [modeSourceNorm_L1_const_mul s _ _ (fun l =>
    (modeMonomial_measurable (fun i => sourceDensity_measurable s (f (w.2 i))) l).aestronglyMeasurable)]
  exact mul_le_mul_right (modeMonomial_L1 (fun i => sourceDensity_measurable s (f (w.2 i)))) _

/-- The density of the analytic source substitution is the coefficient
series used in the original Fourier residual, almost everywhere per mode. -/
theorem sourceDensity_sourceTaylorExpansion_sum (s : ℕ) (a : TaylorWord ι → ℝ)
    (f : ι → HarmonicLp 1)
    (h : (∑' w, modeTaylorMajorant s a (fun i => sourceDensity s (f i)) w) < ∞) (l : ℤ) :
    sourceDensity s ((sourceTaylorExpansion s a).sum f) l =ᵐ[volume]
      modeTaylorSeries a (fun i => sourceDensity s (f i)) l := by
  let u (w : TaylorWord ι) := sourceTaylorWord s a w.1 w.2 (fun _ => f)
  have hb : (∑' w, ‖u w‖ₑ) ≠ ∞ := ((ENNReal.tsum_le_tsum (sourceTaylorWord_apply_enorm_le s a f)).trans_lt h).ne
  have hs : Summable u := (tsum_enorm_ne_top_iff_summable_norm.mp hb).of_norm
  have he : (sourceTaylorExpansion s a).sum f = ∑' w, u w := by
    rw [hs.tsum_sigma]
    unfold FormalMultilinearSeries.sum
    have hDegree (n : ℕ) : sourceTaylorExpansion s a (n + 1) (fun _ => f) = ∑' w, u ⟨n, w⟩ := by
      rw [tsum_fintype]
      simp only [sourceTaylorExpansion, sum_apply]
      rfl
    rw [tsum_eq_zero_add' (hs.sigma.congr fun n => (hDegree n).symm)]
    rw [show sourceTaylorExpansion s a 0 (fun _ => f) = 0 from rfl, zero_add]
    exact tsum_congr hDegree
  rw [he]
  filter_upwards [sourceDensity_tsum s hb l, ae_all_iff.mpr (sourceDensity_sourceTaylorWord s a f · l)] with k hk hw
  rw [hk]
  exact tsum_congr hw

end QG.Scalar.Geometry.AuxiliaryPrice
