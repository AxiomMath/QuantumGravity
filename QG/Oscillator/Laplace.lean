import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Vanishing of an even exponential-type series with exponential decay on the real line. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Oscillator

private def halfLine : Measure ℝ := volume.restrict (Ioi 0)

private theorem ae_pos_halfLine : ∀ᵐ t : ℝ ∂halfLine, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

private def laplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t, Complex.exp (z * -(t : ℂ)) * f t ∂halfLine

private theorem integrable_pow_exp_halfLine {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-c * t)) halfLine := by
  simpa only [halfLine, IntegrableOn, Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg k)) one_pos hc)

private theorem integral_pow_exp_halfLine {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (∫ t : ℝ, t ^ k * Real.exp (-c * t) ∂halfLine) = c⁻¹ ^ (k + 1) * k.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (by positivity) hc
  have hpow : (1 / c) ^ ((k : ℝ) + 1) = (c⁻¹) ^ (k + 1 : ℕ) := by
    rw [← Nat.cast_succ, Real.rpow_natCast, one_div]
  simpa only [halfLine, add_sub_cancel_right, Real.rpow_natCast, hpow,
    Real.Gamma_nat_eq_factorial, neg_mul] using h

private theorem norm_laplace_integrand_le {f : ℝ → ℂ} {b B q : ℝ}
    (hf : ∀ t : ℝ, ‖f t‖ * Real.exp (b * |t|) ≤ B)
    {z : ℂ} (hz : q ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (z * -(t : ℂ)) * f t‖ ≤ B * Real.exp (-(b + q) * t) := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (z * -(t : ℂ)).re = -z.re * t := by simp [Complex.mul_re, neg_mul]
  rw [hre]
  have he : Real.exp (-z.re * t) ≤ Real.exp (-q * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) ht)
  calc
    _ ≤ Real.exp (-q * t) * ‖f t‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = (‖f t‖ * Real.exp (b * |t|)) * Real.exp (-(b + q) * t) := by
      rw [abs_of_nonneg ht, mul_assoc, ← Real.exp_add, mul_comm]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hf t) (Real.exp_nonneg _)

private theorem differentiableAt_laplace {f : ℝ → ℂ} {b B : ℝ}
    (hcont : Continuous f) (hf : ∀ t : ℝ, ‖f t‖ * Real.exp (b * |t|) ≤ B)
    {z : ℂ} (hz : -b < z.re) : DifferentiableAt ℂ (laplace f) z := by
  let q := (z.re - b) / 2
  have hq : q < z.re := by dsimp [q]; linarith
  have hc : 0 < b + q := by dsimp [q]; linarith
  have hnbhd : {w : ℂ | q < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hq
  have hexp : Integrable (fun t : ℝ => Real.exp (-(b + q) * t)) halfLine :=
    exp_neg_integrableOn_Ioi 0 hc
  apply HasDerivAt.differentiableAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := halfLine)
    (F := fun w t => Complex.exp (w * -(t : ℂ)) * f t)
    (F' := fun w t => -(t : ℂ) * (Complex.exp (w * -(t : ℂ)) * f t))
    (bound := fun t => B * (t * Real.exp (-(b + q) * t))) hnbhd
      ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun w => Continuous.aestronglyMeasurable (by fun_prop)
  · exact (hexp.const_mul B).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_pos_halfLine.mono fun _ ht => norm_laplace_integrand_le hf hq.le ht.le)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine ae_pos_halfLine.mono fun t ht w hw => ?_
    change q < w.re at hw
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc
      _ ≤ t * (B * Real.exp (-(b + q) * t)) :=
        mul_le_mul_of_nonneg_left (norm_laplace_integrand_le hf hw.le ht.le) ht.le
      _ = _ := by ring
  · simpa only [pow_one] using ((integrable_pow_exp_halfLine hc 1).const_mul B)
  · refine ae_of_all _ fun t w _ => ?_
    have hd := (((hasDerivAt_id w).mul_const (-(t : ℂ))).cexp).mul_const (f t)
    simpa only [id_eq, one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using hd

private theorem analyticOnNhd_laplace {f : ℝ → ℂ} {b B : ℝ}
    (hcont : Continuous f) (hf : ∀ t : ℝ, ‖f t‖ * Real.exp (b * |t|) ≤ B) :
    AnalyticOnNhd ℂ (laplace f) {z : ℂ | -b < z.re} :=
  (show DifferentiableOn ℂ (laplace f) {z : ℂ | -b < z.re} from
    fun _ hz => (differentiableAt_laplace hcont hf hz).differentiableWithinAt).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)

private theorem norm_laplace_le {f : ℝ → ℂ} {b B : ℝ} (hb : 0 < b)
    (hf : ∀ t : ℝ, ‖f t‖ * Real.exp (b * |t|) ≤ B) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplace f z‖ ≤ B * b⁻¹ := by
  unfold laplace
  have hint := (exp_neg_integrableOn_Ioi (0 : ℝ) hb).const_mul B
  have h := norm_integral_le_of_norm_le (μ := halfLine) hint
    (ae_pos_halfLine.mono fun _ ht => by
      simpa only [add_zero] using norm_laplace_integrand_le hf hz ht.le)
  have h₀ : (∫ t, Real.exp (-b * t) ∂halfLine) = b⁻¹ := by
    simpa using integral_pow_exp_halfLine hb 0
  rwa [integral_const_mul, h₀] at h

private theorem laplace_hasSum {f : ℝ → ℂ} {u : ℕ → ℂ} {C R : ℝ}
    (hR : 0 < R) (hu : ∀ k, ‖u k‖ ≤ C * R ^ k)
    (hs : ∀ t : ℝ, HasSum (fun k : ℕ => u k * (t : ℂ) ^ k / (k.factorial : ℂ)) (f t))
    {s : ℝ} (hsR : R < s) :
    HasSum (fun k => (s⁻¹ : ℝ) * (u k * ((s⁻¹ : ℝ) : ℂ) ^ k)) (laplace f s) := by
  have hs₀ : 0 < s := hR.trans hsR
  let F (k : ℕ) (t : ℝ) : ℂ :=
    (u k / (k.factorial : ℂ)) * ((t : ℂ) ^ k * (Real.exp (-s * t) : ℝ))
  have hnorm (k : ℕ) : ∀ᵐ t ∂halfLine,
      ‖F k t‖ = (‖u k‖ / (k.factorial : ℝ)) * (t ^ k * Real.exp (-s * t)) := by
    refine ae_pos_halfLine.mono fun t ht => ?_
    simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
  have hint (k : ℕ) : Integrable (F k) halfLine :=
    ((integrable_pow_exp_halfLine hs₀ k).const_mul _).mono'
      (Continuous.aestronglyMeasurable (by unfold F; fun_prop)) ((hnorm k).mono fun _ h => h.le)
  have hfactorial (k : ℕ) : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnormInt (k : ℕ) : (∫ t, ‖F k t‖ ∂halfLine) = ‖u k‖ * s⁻¹ ^ (k + 1) := by
    rw [integral_congr_ae (hnorm k), integral_const_mul, integral_pow_exp_halfLine hs₀]
    field_simp
  have hsumNorm : Summable (fun k => ∫ t, ‖F k t‖ ∂halfLine) := by
    simp only [hnormInt]
    have hg := (summable_geometric_of_lt_one
      (mul_nonneg hR.le (inv_nonneg.mpr hs₀.le)) (by
        rw [← div_eq_mul_inv]
        exact (div_lt_one hs₀).mpr hsR)).mul_left (C * s⁻¹)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (by positivity))
      (fun k => ?_) hg
    calc
      _ ≤ (C * R ^ k) * s⁻¹ ^ (k + 1) := mul_le_mul_of_nonneg_right (hu k) (by positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have hpoint (t : ℝ) : (∑' k, F k t) = Complex.exp ((s : ℂ) * -(t : ℂ)) * f t := by
    refine Eq.trans ?_ ((hs t).mul_left (Complex.exp ((s : ℂ) * -(t : ℂ)))).tsum_eq
    apply tsum_congr
    intro k
    have he : Complex.exp ((s : ℂ) * -(t : ℂ)) = (Real.exp (-s * t) : ℝ) := by
      rw [Complex.ofReal_exp]
      push_cast
      congr 1
      ring
    rw [he]
    unfold F
    ring
  have hterm (k : ℕ) :
      (∫ t, F k t ∂halfLine) = (s⁻¹ : ℝ) * (u k * ((s⁻¹ : ℝ) : ℂ) ^ k) := by
    unfold F
    rw [integral_const_mul]
    have hcast :
        (∫ t : ℝ, (t : ℂ) ^ k * (Real.exp (-s * t) : ℝ) ∂halfLine) =
          ((∫ t : ℝ, t ^ k * Real.exp (-s * t) ∂halfLine : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using integral_complex_ofReal
        (f := fun t : ℝ => t ^ k * Real.exp (-s * t)) (μ := halfLine)
    rw [hcast, integral_pow_exp_halfLine hs₀]
    push_cast
    have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
    ring
  simpa only [hterm, hpoint, laplace] using hasSum_integral_of_summable_integral_norm hint hsumNorm

private theorem tendsto_line_right (z d : ℂ) :
    Tendsto (fun t : ℝ => z + (t : ℂ) * d) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous (fun t : ℝ => z + (t : ℂ) * d) := by fun_prop
  simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)

private theorem frequently_along_line {z d : ℂ} (hd : d ≠ 0) {P : ℂ → Prop}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, P (z + (t : ℂ) * d)) :
    ∃ᶠ w in 𝓝[≠] z, P w := by
  have ht : Tendsto (fun t : ℝ => z + (t : ℂ) * d) (𝓝[>] 0) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_line_right z d, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
    simpa using mul_ne_zero ht' hd
  exact ht.frequently h.frequently

private theorem laplace_eq_zero_of_odd {f : ℝ → ℂ} {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hcont : Continuous f) (hf : ∀ t : ℝ, ‖f t‖ * Real.exp (b * |t|) ≤ B)
    (hodd : ∀ z : ℂ, z.re ∈ Ioo (-b) b → laplace f z = -laplace f (-z)) :
    ∀ z : ℂ, 0 ≤ z.re → laplace f z = 0 := by
  let L (z : ℂ) := if 0 ≤ z.re then laplace f z else -laplace f (-z)
  have hdiff : Differentiable ℂ L := by
    intro z
    by_cases h : 0 ≤ z.re
    · refine (differentiableAt_laplace hcont hf ((neg_lt_zero.mpr hb).trans_le h)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        ((neg_lt_zero.mpr hb).trans_le h)] with w hw
      change -b < w.re at hw
      by_cases hw' : 0 ≤ w.re
      · simp [L, hw']
      · simpa [L, hw'] using (hodd w ⟨hw, (lt_of_not_ge hw').trans hb⟩).symm
    · have hz : z.re < b := (lt_of_not_ge h).trans hb
      have hzneg : -b < (-z).re := by simpa only [Complex.neg_re] using neg_lt_neg hz
      have hneg : DifferentiableAt ℂ (fun w => -laplace f (-w)) z :=
        ((differentiableAt_laplace hcont hf hzneg).comp z (differentiableAt_id.neg)).neg
      refine hneg.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
      change w.re < b at hw
      by_cases hw' : 0 ≤ w.re
      · simpa [L, hw'] using hodd w ⟨(neg_lt_zero.mpr hb).trans_le hw', hw⟩
      · simp [L, hw']
  have hbounded : Bornology.IsBounded (range L) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨|B| * b⁻¹, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hB]
    by_cases h : 0 ≤ z.re
    · simpa [L, h] using norm_laplace_le hb hf h
    · have hneg : 0 ≤ (-z).re := by rw [Complex.neg_re]; exact neg_nonneg.mpr (le_of_not_ge h)
      simpa [L, h] using norm_laplace_le hb hf hneg
  have hzero : laplace f 0 = 0 := by
    have h := hodd 0 (by simpa using (show (0 : ℝ) ∈ Ioo (-b) b from ⟨neg_lt_zero.mpr hb, hb⟩))
    rw [neg_zero, self_eq_neg] at h
    exact h
  intro z hz
  simpa [L, hz, hzero] using hdiff.apply_eq_apply_of_bounded hbounded z 0

/-- An even series of exponential type that decays exponentially on the real axis is zero. -/
theorem exp_type_vanish {f : ℝ → ℂ} {u : ℕ → ℂ} {b B C R : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R) (hcont : Continuous f)
    (hf : ∀ t : ℝ, ‖f t‖ * Real.exp (b * |t|) ≤ B)
    (hu : ∀ k, ‖u k‖ ≤ C * R^k) (ho : ∀ k : ℕ, u (2*k+1) = 0)
    (hs : ∀ t : ℝ, HasSum (fun k : ℕ => u k * (t:ℂ)^k / (k.factorial : ℂ)) (f t)) :
    ∀ k, u k = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ u
  let H : ℂ → ℂ := p.sum
  let r : NNReal := ⟨R⁻¹, inv_nonneg.mpr hR.le⟩
  have hr : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast inv_pos.mpr hR
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound_nnreal ⟨C, hC.le⟩ fun k => ?_
    change ‖p k‖ * R⁻¹ ^ k ≤ C
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc
      _ ≤ (C * R ^ k) * R⁻¹ ^ k := mul_le_mul_of_nonneg_right (hu k) (by positivity)
      _ = C := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, mul_one]
  have hseries : HasFPowerSeriesOnBall H p 0 r :=
    (p.hasFPowerSeriesOnBall (hr.trans_le hrad)).mono hr hrad
  have hball : Metric.eball (0 : ℂ) (r : ℝ≥0∞) = Metric.ball 0 R⁻¹ :=
    Metric.eball_coe
  have hsum (w : ℂ) : H w = ∑' k, u k * w ^ k := by
    change FormalMultilinearSeries.ofScalarsSum u w = _
    simpa only [smul_eq_mul] using congrFun (FormalMultilinearSeries.ofScalarsSum_eq_tsum
      (E := ℂ) u) w
  have hHeven (w : ℂ) : H (-w) = H w := by
    rw [hsum, hsum]
    apply tsum_congr
    intro k
    rcases Nat.even_or_odd k with he | he
    · rw [he.neg_pow]
    · obtain ⟨m, rfl⟩ := he
      rw [ho m, zero_mul, zero_mul]
  have hanalH : AnalyticOnNhd ℂ H (Metric.ball 0 R⁻¹) := hball ▸ hseries.analyticOnNhd
  have hanalL : AnalyticOnNhd ℂ (laplace f) {z : ℂ | -b < z.re} :=
    analyticOnNhd_laplace hcont hf
  have eventuallyPositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
    eventually_mem_nhdsWithin
  have inv_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
    have hne : w ≠ 0 := by intro he; simp [he] at hw
    rw [Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.mpr hne)
  have inv_analytic {w : ℂ} (hw : w ≠ 0) :
      AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw
  let diskRight := Metric.ball (0 : ℂ) R⁻¹ ∩ Complex.reLm ⁻¹' Ioi (0 : ℝ)
  have hconvex : Convex ℝ diskRight :=
    (convex_ball _ _).inter ((convex_Ioi _).linear_preimage Complex.reLm)
  have hA : AnalyticOnNhd ℂ (fun w : ℂ => laplace f w⁻¹) diskRight := by
    intro w hw
    have hw' : 0 < w.re := hw.2
    have hne : w ≠ 0 := by intro he; simp [he] at hw'
    exact (hanalL _ ((neg_lt_zero.mpr hb).trans (inv_re_pos hw'))).comp (inv_analytic hne)
  have hW : AnalyticOnNhd ℂ (fun w : ℂ => w * H w) diskRight :=
    fun w hw => analyticAt_id.mul (hanalH w hw.1)
  have hsmall {t : ℝ} (ht : 0 < t) (htR : t < R⁻¹) :
      laplace f ((t : ℂ)⁻¹) = (t : ℂ) * H t := by
    have hR' : R < t⁻¹ := (lt_inv_comm₀ hR ht).mpr htR
    have h := (laplace_hasSum hR hu hs hR').tsum_eq
    simp only [inv_inv, Complex.ofReal_inv, tsum_mul_left, ← hsum] at h
    exact h.symm
  let c : ℝ := R⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr hR)
  have hcR : c < R⁻¹ := half_lt_self (inv_pos.mpr hR)
  have hcDisk : (c : ℂ) ∈ diskRight := by
    refine ⟨?_, hc⟩
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (c : ℂ), laplace f w⁻¹ = w * H w := by
    refine frequently_along_line (d := 1) one_ne_zero ?_
    have htR : ∀ᶠ t : ℝ in 𝓝[>] 0, c + t < R⁻¹ := by
      have hcont' : Continuous (fun t : ℝ => c + t) := by fun_prop
      have h : Tendsto (fun t : ℝ => c + t) (𝓝 0) (𝓝 (c + 0)) :=
        hcont'.continuousAt
      rw [add_zero] at h
      exact (h.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hcR)
    filter_upwards [eventuallyPositive, htR] with t ht htR
    simpa only [mul_one, Complex.ofReal_add] using hsmall (add_pos hc ht) htR
  have hEq := hA.eqOn_of_preconnected_of_frequently_eq hW hconvex.isPreconnected hcDisk hfreq
  let G (z : ℂ) : ℂ := z⁻¹ * H z⁻¹
  let outer := {z : ℂ | R < ‖z‖}
  have hopen : IsOpen outer := isOpen_lt continuous_const continuous_norm
  have inv_ball {z : ℂ} (hz : z ∈ outer) : z⁻¹ ∈ Metric.ball (0 : ℂ) R⁻¹ := by
    change R < ‖z‖ at hz
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact (inv_lt_inv₀ (hR.trans hz) hR).mpr hz
  have hanalG : AnalyticOnNhd ℂ G outer := by
    intro z hz
    have hne : z ≠ 0 := by
      intro he
      have : R < ‖z‖ := hz
      simp [he, not_lt.mpr hR.le] at this
    exact (inv_analytic hne).mul ((hanalH _ (inv_ball hz)).comp (inv_analytic hne))
  have hright {z : ℂ} (hz : z ∈ outer) (hre : 0 < z.re) : laplace f z = G z := by
    have h := hEq (show z⁻¹ ∈ diskRight from ⟨inv_ball hz, inv_re_pos hre⟩)
    simpa only [inv_inv] using h
  have hboundary {z : ℂ} (hz : z ∈ outer) (hre : z.re = 0) : laplace f z = G z := by
    have ht := tendsto_line_right z 1
    have hLmem : -b < z.re := hre ▸ neg_lt_zero.mpr hb
    have hcL := (hanalL z hLmem).continuousAt
    have hcG := (hanalG z hz).continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq (hcL.tendsto.comp ht) (hcG.tendsto.comp ht) ?_
    have hnear := ht.eventually (hopen.mem_nhds hz)
    filter_upwards [eventuallyPositive, hnear] with t ht' houter
    exact hright houter (by simpa [Complex.add_re, hre] using ht')
  have hGodd (z : ℂ) : G (-z) = -G z := by
    simp only [G, inv_neg, hHeven, neg_mul]
  let S := Complex.reLm ⁻¹' Ioo (-b) b
  have hS : IsPreconnected S := ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected
  have hL₁ : AnalyticOnNhd ℂ (laplace f) S := fun z hz => hanalL z hz.1
  have hL₂ : AnalyticOnNhd ℂ (fun z : ℂ => -laplace f (-z)) S := by
    intro z hz
    have hre : z.re < b := hz.2
    have hneg : -b < (-z).re := by simpa only [Complex.neg_re] using neg_lt_neg hre
    exact ((hanalL (-z) hneg).comp analyticAt_id.neg).neg
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
  have hz₀re : z₀.re = 0 := by simp [z₀]
  have hz₀ : z₀ ∈ S := by
    change z₀.re ∈ Ioo (-b) b
    rw [hz₀re]
    exact ⟨neg_lt_zero.mpr hb, hb⟩
  have hz₀out : z₀ ∈ outer := by
    change R < ‖((R + 1 : ℝ) : ℂ) * Complex.I‖
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (add_pos hR zero_lt_one)]
    linarith
  have hfreqS : ∃ᶠ z : ℂ in 𝓝[≠] z₀, laplace f z = -laplace f (-z) := by
    refine frequently_along_line (d := Complex.I) Complex.I_ne_zero ?_
    filter_upwards [(tendsto_line_right z₀ Complex.I).eventually (hopen.mem_nhds hz₀out)]
      with t ht
    let z : ℂ := z₀ + (t : ℂ) * Complex.I
    have hre : z.re = 0 := by simp [z, Complex.add_re, hz₀re]
    change laplace f z = -laplace f (-z)
    have hneg : -z ∈ outer := by
      change R < ‖-z‖
      rw [norm_neg]
      exact ht
    rw [hboundary ht hre, hboundary hneg (by simp [Complex.neg_re, hre]), hGodd, neg_neg]
  have hodd := hL₁.eqOn_of_preconnected_of_frequently_eq hL₂ hS hz₀ hfreqS
  have hLzero := laplace_eq_zero_of_odd hb hB hcont hf (fun z hz => hodd hz)
  have hHzeroRight : EqOn H 0 diskRight := by
    intro w hw
    have hpos : 0 < w.re := hw.2
    have h := (hEq hw).symm.trans (hLzero _ (inv_re_pos hpos).le)
    rcases mul_eq_zero.mp h with hzero | hzero
    · simp [hzero] at hpos
    · exact hzero
  have hHzero : H =ᶠ[𝓝 0] 0 := by
    have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R⁻¹ := Metric.mem_ball_self (inv_pos.mpr hR)
    have hdiskOpen : IsOpen diskRight :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hlocal := hHzeroRight.eventuallyEq_of_mem (hdiskOpen.mem_nhds hcDisk)
    have heq := hanalH.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) R⁻¹).isPreconnected hcDisk.1 hlocal
    exact heq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hmem)
  have hp0 := hseries.hasFPowerSeriesAt.eq_zero_of_eventually hHzero
  intro k
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p k fun _ => 1) hp0
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using hcoeff

end QG.Oscillator
