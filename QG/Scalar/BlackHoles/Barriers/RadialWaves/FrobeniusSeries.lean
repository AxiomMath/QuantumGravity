import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrobeniusRecurrence
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section

namespace QG.Scalar.Barriers

open Complex

def frobeniusSeries (d : ℕ → ℂ) (x : ℂ) : ℂ := ∑' n, d n * x ^ n

def frobeniusDerivCoeff (d : ℕ → ℂ) (n : ℕ) : ℂ := (n + 1 : ℕ) * d (n + 1)

theorem frobenius_scaled_bound_all {d : ℕ → ℂ} {h : ℝ} {N : ℕ} (hh : 0 < h)
    (hstep : FrobeniusTailStep d (4 * h / 3) N) :
    ∃ A ≥ (0 : ℝ), ∀ n, frobeniusScale d (4 * h / 3) n ≤ A := by
  let t := 4 * h / 3
  let A₀ := ∑ n ∈ Finset.range (N - 3), frobeniusScale d t n
  let A₁ := frobeniusEdge d h N / (3 / 4 : ℝ) ^ N
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hnon (n) : 0 ≤ frobeniusScale d t n := mul_nonneg (norm_nonneg _) (pow_nonneg ht n)
  have ha₀ : 0 ≤ A₀ := Finset.sum_nonneg fun n _ => hnon n
  have ha₁ : 0 ≤ A₁ := div_nonneg (frobeniusEdge_nonneg d hh.le N) (by positivity)
  refine ⟨A₀ + A₁, add_nonneg ha₀ ha₁, fun n => ?_⟩
  by_cases hn : n < N - 3
  · exact (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_range.mpr hn)).trans
      (le_add_of_nonneg_right ha₁)
  · exact (frobenius_scaled_bound hh hstep (le_of_not_gt hn)).trans (le_add_of_nonneg_left ha₀)

theorem frobenius_analytic {d : ℕ → ℂ} {t A : ℝ} (ht : 0 < t)
    (hb : ∀ n, frobeniusScale d t n ≤ A) {x : ℂ} (hx : ‖x‖ < t) :
    AnalyticAt ℂ (frobeniusSeries d) x := by
  let p := FormalMultilinearSeries.ofScalars ℂ d
  let r : NNReal := ( ⟨t, ht.le⟩)
  have hr : (r : ENNReal) ≤ p.radius := p.le_radius_of_bound A (r := r)
    (fun n => by
      change ‖FormalMultilinearSeries.ofScalars ℂ d n‖ * t ^ n ≤ A
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact hb n)
  have hmem : x ∈ Metric.eball 0 p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (by exact_mod_cast hx) hr
  have he : p.sum = frobeniusSeries d := by
    funext y
    exact FormalMultilinearSeries.ofScalars_sum_eq d y
  rw [← he]
  exact p.analyticOnNhd x hmem

private theorem shifted_power_geometric {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (q k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + q) ^ k * r ^ n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one k (r := r)
    (by simpa [Real.norm_of_nonneg hr.le] using hr₁)
  have hshift := (summable_nat_add_iff q).2 hs
  convert hshift.div_const (r ^ q) using 1
  funext n
  push_cast
  rw [pow_add]
  field_simp

private theorem frobenius_majorant {d : ℕ → ℂ} {t R A : ℝ} {q k : ℕ}
    (ht : 0 < t) (hR : 0 < R) (hRt : R < t)
    (hb : ∀ n, frobeniusScale d t n ≤ A * ((n : ℝ) + q) ^ k) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (n : ℕ) (x : ℂ), ‖x‖ ≤ R → ‖d n * x ^ n‖ ≤ u n := by
  let r := R / t
  refine ⟨fun n => A * (((n : ℝ) + q) ^ k * r ^ n), ?_, ?_⟩
  · exact (shifted_power_geometric (div_pos hR ht) ((div_lt_one ht).2 hRt) q k).mul_left A
  · intro n x hx
    simp only [norm_mul, norm_pow]
    calc
      _ ≤ ‖d n‖ * R ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
      _ = frobeniusScale d t n * r ^ n := by
        simp only [frobeniusScale, r, div_pow]
        field_simp
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb n) (by dsimp [r]; positivity)

theorem frobenius_deriv_bound {d : ℕ → ℂ} {t A : ℝ} {q k : ℕ}
    (ht : 0 < t) (hA : 0 ≤ A)
    (hb : ∀ n, frobeniusScale d t n ≤ A * ((n : ℝ) + q) ^ k) (n : ℕ) :
    frobeniusScale (frobeniusDerivCoeff d) t n ≤
      (A / t) * ((n : ℝ) + (q + 1 : ℕ)) ^ (k + 1) := by
  have hm := mul_le_mul_of_nonneg_left (hb (n + 1)) ((by positivity) : 0 ≤ ((n : ℝ) + 1) / t)
  have he : (n : ℝ) + (q + 1 : ℕ) = ((n + 1 : ℕ) : ℝ) + q := by push_cast; ring
  calc
    _ = (((n : ℝ) + 1) / t) * frobeniusScale d t (n + 1) := by
      simp only [frobeniusScale, frobeniusDerivCoeff, norm_mul, Complex.norm_natCast]
      push_cast
      rw [pow_succ]
      field_simp
    _ ≤ ((n : ℝ) + 1) / t * (A * (((n + 1 : ℕ) : ℝ) + q) ^ k) := hm
    _ = (A / t) * (((n : ℝ) + (q + 1 : ℕ)) ^ k * ((n : ℝ) + 1)) := by rw [he]; ring
    _ ≤ _ := by
      rw [pow_succ]
      gcongr
      push_cast
      linarith

theorem frobenius_summable {d : ℕ → ℂ} {t A : ℝ} {q k : ℕ}
    (ht : 0 < t) (hb : ∀ n, frobeniusScale d t n ≤ A * ((n : ℝ) + q) ^ k)
    {x : ℂ} (hx : ‖x‖ < t) : Summable fun n => d n * x ^ n := by
  let R := (‖x‖ + t) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRt : R < t := by dsimp [R]; linarith
  obtain ⟨u, hu, hb⟩ := frobenius_majorant ht hR hRt hb
  exact Summable.of_norm_bounded hu (fun n => hb n x (by dsimp [R]; linarith))

private theorem frobenius_hasDerivAt {d : ℕ → ℂ} {t A : ℝ} {q k : ℕ}
    (ht : 0 < t) (hA : 0 ≤ A)
    (hb : ∀ n, frobeniusScale d t n ≤ A * ((n : ℝ) + q) ^ k)
    {x : ℂ} (hx : ‖x‖ < t) :
    HasDerivAt (frobeniusSeries d) (frobeniusSeries (frobeniusDerivCoeff d) x) x := by
  let R := (‖x‖ + t) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRt : R < t := by dsimp [R]; linarith
  have hb' := frobenius_deriv_bound ht hA hb
  obtain ⟨u, hu, hdom⟩ := frobenius_majorant ht hR hRt hb'
  let term (n : ℕ) (y : ℂ) := d n * y ^ n
  let term' (n : ℕ) (y : ℂ) :=
    match n with
    | 0 => 0
    | m + 1 => frobeniusDerivCoeff d m * y ^ m
  let u' (n : ℕ) :=
    match n with
    | 0 => 0
    | m + 1 => u m
  have hu' : Summable u' := (summable_nat_add_iff 1).1 hu
  have hterm (n : ℕ) (y : ℂ) : HasDerivAt (term n) (term' n y) y := by
    cases n with
    | zero => simpa [term, term'] using hasDerivAt_const y (d 0)
    | succ n =>
      convert ((hasDerivAt_pow (n + 1) y).const_mul (d (n + 1))) using 1
      simp [term', frobeniusDerivCoeff]
      ring
  have hnorm (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball 0 R) : ‖term' n y‖ ≤ u' n := by
    have hy' : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
    cases n with
    | zero => simp [term', u']
    | succ n => exact hdom n y hy'
  have h₀ : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hxR : x ∈ Metric.ball 0 R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
  have hsum := hasDerivAt_tsum_of_isPreconnected hu' Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (fun n y _ => hterm n y) hnorm h₀
    (frobenius_summable ht hb (by simpa using ht : ‖(0 : ℂ)‖ < t)) hxR
  have hs' : Summable (fun n => term' n x) :=
    (summable_nat_add_iff 1).1 (frobenius_summable ht hb' hx)
  have he : ∑' n, term' n x = frobeniusSeries (frobeniusDerivCoeff d) x := by
    simpa [frobeniusSeries, term'] using (hs'.sum_add_tsum_nat_add 1).symm
  rw [he] at hsum
  exact hsum

theorem frobenius_series_derivatives {d : ℕ → ℂ} {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hb : ∀ n, frobeniusScale d t n ≤ A) {x : ℂ} (hx : ‖x‖ < t) :
    HasDerivAt (frobeniusSeries d) (frobeniusSeries (frobeniusDerivCoeff d) x) x ∧
    HasDerivAt (frobeniusSeries (frobeniusDerivCoeff d))
      (frobeniusSeries (frobeniusDerivCoeff (frobeniusDerivCoeff d)) x) x := by
  have hb₀ : ∀ n, frobeniusScale d t n ≤ A * ((n : ℝ) + (0 : ℕ)) ^ (0 : ℕ) :=
    fun n => by simpa using hb n
  exact ⟨frobenius_hasDerivAt ht hA hb₀ hx,
    frobenius_hasDerivAt ht (div_nonneg hA ht.le) (frobenius_deriv_bound ht hA hb₀) hx⟩

end QG.Scalar.Barriers
