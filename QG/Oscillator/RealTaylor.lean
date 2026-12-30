import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A real Taylor identity from uniform factorial derivative bounds and exponential initial data. -/

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace QG.Oscillator

private def taylorSeries (F : ℕ → ℝ → ℂ) (a : ℝ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (F k a / (k.factorial : ℂ))

private theorem taylorSeries_apply (F : ℕ → ℝ → ℂ) (a u : ℝ) (k : ℕ) :
    taylorSeries F a k (fun _ => u) = F k a * (u : ℂ) ^ k / (k.factorial : ℂ) := by
  rw [taylorSeries, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Complex.real_smul, Complex.ofReal_pow]
  ring

private theorem taylorSeries_norm (F : ℕ → ℝ → ℂ) (a : ℝ) (k : ℕ) :
    ‖taylorSeries F a k‖ = ‖F k a‖ / (k.factorial : ℝ) := by
  rw [taylorSeries, ContinuousMultilinearMap.norm_mkPiRing, norm_div, Complex.norm_natCast]

private theorem iteratedDeriv_family {F : ℕ → ℝ → ℂ}
    (hd : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t) (k : ℕ) :
    iteratedDeriv k (F 0) = F k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hd k t).deriv

private theorem contDiff_family {F : ℕ → ℝ → ℂ}
    (hd : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t) (n : ℕ) :
    ContDiff ℝ (n : ℕ∞) (F 0) := by
  induction n with
  | zero =>
    change ContDiff ℝ 0 (F 0)
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hd 0 t).continuousAt)
  | succ n ih =>
    apply contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mpr
    refine ⟨ih, ?_⟩
    have he : deriv (F n) = F (n + 1) := funext fun t => (hd n t).deriv
    rw [iteratedDeriv_family hd, contDiff_one_iff_deriv, he]
    exact ⟨fun t => (hd n t).differentiableAt,
      continuous_iff_continuousAt.mpr fun t => (hd (n + 1) t).continuousAt⟩

private theorem taylor_remainder {F : ℕ → ℝ → ℂ} {B R : ℝ}
    (hd : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t)
    (hb : ∀ k t, ‖F k t‖ ≤ B * R ^ k * (k.factorial : ℝ))
    (a u : ℝ) (n : ℕ) :
    ‖F 0 (a + u) - ∑ k ∈ Finset.range (n + 1), taylorSeries F a k (fun _ => u)‖ ≤
      B * ((n + 1 : ℕ) : ℝ) * (R * |u|) ^ (n + 1) := by
  let G (k : ℕ) (s : ℝ) : ℂ := (u : ℂ) ^ k * F k (a + s * u)
  have hG (k : ℕ) (s : ℝ) : HasDerivAt (G k) (G (k + 1) s) s := by
    have hparam : HasDerivAt (fun s => a + s * u) u s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const u).const_add a
    have h := ((hd k (a + s * u)).scomp s hparam).const_mul ((u : ℂ) ^ k)
    simpa only [G, Function.comp_def, Complex.real_smul, pow_succ, mul_assoc] using h
  let I := Set.Icc (0 : ℝ) 1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hderiv (k : ℕ) (s : ℝ) (hs : s ∈ I) : iteratedDerivWithin k (G 0) I s = G k s := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hI (contDiff_family hG k).contDiffAt hs,
      iteratedDeriv_family hG k]
  have hbound (s : ℝ) (hs : s ∈ I) :
      ‖iteratedDerivWithin (n + 1) (G 0) I s‖ ≤
        B * (R * |u|) ^ (n + 1) * ((n + 1).factorial : ℝ) := by
    rw [hderiv _ _ hs]
    simp only [G, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    calc
      _ ≤ |u| ^ (n + 1) * (B * R ^ (n + 1) * ((n + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
      _ = _ := by ring
  have hpoly : taylorWithinEval (G 0) n I 0 1 =
      ∑ k ∈ Finset.range (n + 1), taylorSeries F a k (fun _ => u) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hderiv _ _ (by simp [I]), taylorSeries_apply]
    simp only [G, sub_zero, one_pow, mul_one, zero_mul, add_zero, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have hrem := taylor_mean_remainder_bound (n := n) (zero_le_one : (0 : ℝ) ≤ 1)
    (contDiff_family hG (n + 1)).contDiffOn (show (1 : ℝ) ∈ I by simp [I]) hbound
  rw [hpoly] at hrem
  simp only [G, pow_zero, one_mul, sub_zero, one_pow, mul_one] at hrem
  convert hrem using 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp [show (n.factorial : ℝ) ≠ 0 by positivity]

private theorem local_taylor {F : ℕ → ℝ → ℂ} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hd : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t)
    (hb : ∀ k t, ‖F k t‖ ≤ B * R ^ k * (k.factorial : ℝ)) (a : ℝ) :
    ∃ r, HasFPowerSeriesOnBall (F 0) (taylorSeries F a) a r := by
  let r : ℝ≥0 := ⟨(2 * R)⁻¹, by positivity⟩
  have hr : 0 < r := by
    change 0 < (2 * R)⁻¹
    positivity
  have hrR : R * (r : ℝ) = 1 / 2 := by
    change R * (2 * R)⁻¹ = 1 / 2
    field_simp [hR.ne']
  have hrad : (r : ℝ≥0∞) ≤ (taylorSeries F a).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left B)
    rw [taylorSeries_norm]
    calc
      _ ≤ (B * R ^ k) * (r : ℝ) ^ k := by
        have hk : ‖F k a‖ / (k.factorial : ℝ) ≤ B * R ^ k :=
          (div_le_iff₀ (by positivity)).mpr (hb k a)
        exact mul_le_mul hk le_rfl (by positivity) (mul_nonneg hB.le (pow_nonneg hR.le _))
      _ = B * (1 / 2 : ℝ) ^ k := by rw [mul_assoc B, ← mul_pow, hrR]
  refine ⟨(r : ℝ≥0∞), hrad, ENNReal.coe_pos.mpr hr, ?_⟩
  intro u hu
  have hsmall : R * |u| < 1 := by
    have hlt : |u| < (r : ℝ) := by
      rw [Metric.mem_eball, edist_lt_coe] at hu
      change (nndist u 0 : ℝ) < (r : ℝ) at hu
      rwa [← dist_nndist, Real.dist_eq, sub_zero] at hu
    calc
      R * |u| < R * (r : ℝ) := mul_lt_mul_of_pos_left hlt hR
      _ < 1 := by rw [hrR]; norm_num
  have hsum := (taylorSeries F a).hasSum (Metric.eball_subset_eball hrad hu)
  have hseq : Tendsto
      (fun n => ∑ k ∈ Finset.range (n + 1), taylorSeries F a k (fun _ => u))
      atTop (𝓝 (F 0 (a + u))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdecay : Tendsto (fun n : ℕ => B * (n * (R * |u|) ^ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_self_mul_const_pow_of_lt_one (by positivity) hsmall).const_mul B
    refine squeeze_zero (g := fun n : ℕ => B * ((n + 1 : ℕ) : ℝ) * (R * |u|) ^ (n + 1))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [norm_sub_rev]
      exact taylor_remainder hd hb a u n
    · simpa only [Function.comp_def, mul_assoc] using hdecay.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_nhds_unique (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hseq
  exact he ▸ hsum

private theorem taylor_radius_top {F : ℕ → ℝ → ℂ} {C S : ℝ}
    (hC : 0 < C) (hS : 0 < S) (hc : ∀ k, ‖F k 0‖ ≤ C * S ^ k) : (taylorSeries F 0).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((Real.summable_pow_div_factorial (S * (r : ℝ))).mul_left C)
  rw [taylorSeries_norm]
  calc
    _ ≤ (C * S ^ k / (k.factorial : ℝ)) * (r : ℝ) ^ k :=
      mul_le_mul (div_le_div_of_nonneg_right (hc k) (by positivity)) le_rfl (by positivity)
        (div_nonneg (mul_nonneg hC.le (pow_nonneg hS.le _)) (by positivity))
    _ = C * ((S * (r : ℝ)) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring

/-- Uniform factorial derivative bounds give local analyticity. Exponentially bounded
derivatives at zero make the Taylor series converge to the function everywhere on the real line. -/
theorem real_taylor {F : ℕ → ℝ → ℂ} {B R C S : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hC : 0 < C) (hS : 0 < S)
    (hd : ∀ (k : ℕ) (t : ℝ), HasDerivAt (F k) (F (k + 1) t) t)
    (hb : ∀ (k : ℕ) (t : ℝ), ‖F k t‖ ≤ B * R ^ k * (k.factorial : ℝ))
    (hc : ∀ k, ‖F k 0‖ ≤ C * S ^ k) (t : ℝ) :
    HasSum (fun k : ℕ => F k 0 * (t : ℂ) ^ k / (k.factorial : ℂ)) (F 0 t) := by
  let p := taylorSeries F 0
  have htop : p.radius = ⊤ := taylor_radius_top hC hS hc
  have hsum (x : ℝ) : HasSum (fun k => p k (fun _ => x)) (p.sum x) :=
    p.hasSum (by rw [htop, Metric.eball_top]; exact Set.mem_univ _)
  have hF : AnalyticOnNhd ℝ (F 0) Set.univ := fun a _ =>
    let ⟨_, h⟩ := local_taylor hB hR hd hb a
    h.analyticAt
  have hp : AnalyticOnNhd ℝ p.sum Set.univ := by
    simpa only [htop, Metric.eball_top] using p.analyticOnNhd
  obtain ⟨_, hlocal⟩ := local_taylor hB hR hd hb 0
  have hnear : p.sum =ᶠ[𝓝 0] F 0 := by
    filter_upwards [hlocal.eventually_hasSum_sub] with x hx
    rw [sub_zero] at hx
    exact (hsum x).unique hx
  have he := hp.eq_of_eventuallyEq hF hnear
  simpa only [p, taylorSeries_apply, he] using hsum t

end QG.Oscillator
