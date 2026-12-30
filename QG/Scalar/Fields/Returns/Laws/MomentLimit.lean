import QG.Scalar.Fields.Returns.Laws.ChargeGaussian
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! From mixed charge moments to weak convergence, including degenerate covariance. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace ENNReal NNReal

namespace QG.Scalar.Fields
open ScalarModel

/-- The integrability and convergence of each mixed monomial in `WeakMoments`. -/
def ChargeMomentConvergence (μ : ℕ → Measure Four) (ν : Measure Four) : Prop :=
  ∀ a : Index → ℕ, let f := fun p : Four => ∏ i, at4 p i ^ a i
    Integrable f ν ∧ (∀ᶠ n in atTop, Integrable f (μ n)) ∧
    Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 (∫ p, f p ∂ν))

private theorem dot4_sum (u p : Four) : dot4 u p = ∑ i, at4 u i * at4 p i := by
  simp [dot4, at4, Fin.sum_univ_succ, PiLp.inner_apply, mul_comm]

private theorem continuous_dot4 (u : Four) : Continuous (dot4 u) := by
  unfold dot4
  fun_prop

private theorem dot4_smul_left (t : ℝ) (u p : Four) : dot4 (t • u) p = t * dot4 u p := by
  simp only [dot4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

theorem charge_projected_moments {μ : ℕ → Measure Four} {ν : Measure Four}
    (h : ChargeMomentConvergence μ ν) (u : Four) (k : ℕ) :
    Integrable (fun x => dot4 u x ^ k) ν ∧
      (∀ᶠ n in atTop, Integrable (fun x => dot4 u x ^ k) (μ n)) ∧
      Tendsto (fun n => ∫ x, dot4 u x ^ k ∂μ n) atTop (𝓝 (∫ x, dot4 u x ^ k ∂ν)) := by
  classical
  let s := Finset.piAntidiag (Finset.univ : Finset Index) k
  let w (a : Index → ℕ) : ℝ :=
    (Nat.multinomial Finset.univ a : ℝ) * ∏ i, at4 u i ^ a i
  let f (a : Index → ℕ) (p : Four) := ∏ i, at4 p i ^ a i
  have he (p : Four) : dot4 u p ^ k = ∑ a ∈ s, w a * f a p := by
    rw [dot4_sum, Finset.sum_pow_eq_sum_piAntidiag]
    apply Finset.sum_congr rfl
    intro a _
    simp only [w, f, mul_pow, Finset.prod_mul_distrib, mul_assoc]
  have hν (a : Index → ℕ) : Integrable (fun p => w a * f a p) ν :=
    (h a).1.const_mul _
  have hμ : ∀ᶠ n in atTop, ∀ a ∈ s, Integrable (fun p => w a * f a p) (μ n) :=
    s.eventually_all.mpr fun a _ => (h a).2.1.mono fun _ ha => ha.const_mul _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun a _ => hν a,
    hμ.mono fun _ hn => integrable_finsetSum _ hn, ?_⟩
  rw [integral_finsetSum _ (fun a _ => hν a)]
  apply Tendsto.congr' (hμ.mono fun n hn => (integral_finsetSum _ hn).symm)
  apply tendsto_finsetSum
  intro a _
  simp_rw [integral_const_mul]
  exact ((h a).2.2).const_mul _

theorem charge_projected_gaussian {ν : Measure Four} [IsProbabilityMeasure ν]
    (c : Constants) (r : Amp)
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) (u : Four) :
    ν.map (dot4 u) = gaussianReal 0 ⟨quadCharge c r u, by
      exact integral_nonneg fun p => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩ := by
  have hm := (continuous_dot4 u).measurable
  let _ : IsProbabilityMeasure (ν.map (dot4 u)) := inferInstance
  let v : ℝ≥0 := ⟨quadCharge c r u, by
    exact integral_nonneg fun p => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  change ν.map (dot4 u) = gaussianReal 0 v
  refine Measure.ext_of_charFun (μ := ν.map (dot4 u)) (ν := gaussianReal 0 v) ?_
  funext t
  have hproj : charFun (ν.map (dot4 u)) t = characteristic ν (t • u) := by
    rw [charFun_apply, characteristic, integral_map hm.aemeasurable]
    · apply integral_congr_ae
      exact ae_of_all _ fun p => by
        simp only [cis, dot4_smul_left, Real.inner_apply, Complex.ofReal_mul]
        congr 1
        ring
    · exact (show Continuous (fun x : ℝ => Complex.exp ((⟪x, t⟫_ℝ : ℝ) * Complex.I)) by
        fun_prop).aestronglyMeasurable
  have hquad : quadCharge c r (t • u) = t ^ 2 * quadCharge c r u := by
    unfold quadCharge
    simp only [dot4_smul_left, mul_pow, mul_assoc, integral_const_mul]
  rw [hproj, hν, hquad, charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  rw [show (v : ℝ) = quadCharge c r u from rfl]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

private theorem quadraticExp_iterated (v : ℝ) (n : ℕ) :
    iteratedDeriv (2 * n) (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 /
      ((2 * n).factorial : ℝ) = (v / 2) ^ n / (n.factorial : ℝ) := by
  let g (t : ℝ) := Real.exp (v * t ^ 2 / 2)
  have hg (m : ℕ) : ContDiff ℝ m g := by dsimp [g]; fun_prop
  have hderiv : deriv g = fun t => v * (t * g t) := by
    funext t
    dsimp [g]
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
      DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
    ring
  have hstep (m : ℕ) : iteratedDeriv (m + 2) g 0 =
      v * ((m + 1 : ℕ) : ℝ) * iteratedDeriv m g 0 := by
    rw [show m + 2 = m + 1 + 1 by omega, iteratedDeriv_succ', hderiv,
      iteratedDeriv_const_mul_field v (fun t => t * g t), iteratedDeriv_fun_mul
        (f := fun t : ℝ => t) (contDiff_id.contDiffAt) (hg (m + 1)).contDiffAt]
    have he :
        (∑ i ∈ Finset.range (m + 1 + 1),
          ((m + 1).choose i : ℝ) * iteratedDeriv i (fun t : ℝ => t) 0 *
            iteratedDeriv (m + 1 - i) g 0) =
          ((m + 1 : ℕ) : ℝ) * iteratedDeriv m g 0 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hi
        simp [iteratedDeriv_fun_id_zero, hi]
      · intro hi
        exfalso
        exact hi (Finset.mem_range.mpr (by omega))
    rw [he, mul_assoc]
  change iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℝ) = _
  induction n with
  | zero => simp [g]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, hstep, pow_succ,
      show (2 * n + 2).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) by
        rw [Nat.factorial_succ, Nat.factorial_succ], Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul]
    calc
      _ = (iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℝ)) *
          ((v / 2) / (n + 1 : ℝ)) := by
            push_cast
            field_simp
      _ = _ := by rw [ih]; push_cast; field_simp

private theorem projected_even_normalized {ν : Measure Four} [IsProbabilityMeasure ν]
    (c : Constants) (r : Amp)
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) (u : Four) (n : ℕ) :
    (∫ p, dot4 u p ^ (2 * n) ∂ν) / ((2 * n).factorial : ℝ) =
      (quadCharge c r u / 2) ^ n / (n.factorial : ℝ) := by
  have hg := charge_projected_gaussian c r hν u
  let v : ℝ≥0 := ⟨quadCharge c r u, by
    exact integral_nonneg fun p => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  have he : ν.map (dot4 u) = gaussianReal 0 v := hg
  rw [← integral_map (continuous_dot4 u).measurable.aemeasurable
      (show AEStronglyMeasurable (fun t : ℝ => t ^ (2 * n)) (ν.map (dot4 u)) from
        (continuous_id.pow _).aestronglyMeasurable), he]
  have hD := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v)
    (by rw [integrableExpSet_id_gaussianReal, interior_univ]; exact mem_univ _) (2 * n)
  rw [mgf_id_gaussianReal] at hD
  simp only [zero_mul, zero_add] at hD
  change iteratedDeriv (2 * n) (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 =
    (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 v) at hD
  rw [← hD]
  exact quadraticExp_iterated _ _

private def cisTaylor (d : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range d, ((k.factorial : ℝ)⁻¹ : ℝ) • (Complex.I * x) ^ k

private theorem cis_remainder (x : ℝ) (n : ℕ) :
    ‖cis x - cisTaylor (n + 1) x‖ ≤ ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let z : ℂ := Complex.I * x
  let f (t : ℝ) := Complex.exp (z * t)
  have hf (m : ℕ) : ContDiff ℝ m f :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hderiv (t : ℝ) : HasDerivAt f (z * f t) t := by
    have hc : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
    simpa only [f, mul_comm (Complex.exp _)] using hc.cexp
  have hiter (k : ℕ) (t : ℝ) : iteratedDeriv k f t = z ^ k * f t := by
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, show iteratedDeriv k f = fun t => z ^ k * f t from funext ih]
      rw [show deriv (fun t => z ^ k * f t) t = z ^ k * (z * f t) from
        ((hderiv t).const_mul (z ^ k)).deriv, pow_succ]
      simp only [z, mul_assoc]
  have hdiff : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have htay : taylorWithinEval f n (uIcc 0 1) 0 1 = cisTaylor (n + 1) x := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hf k).contDiffAt (left_mem_uIcc),
      hiter, show f 0 = 1 by simp [f]]
    simp [z]
  have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := 1) (n := n) (hf (n + 1)).contDiffOn
  rw [htay, show f 1 = cis x by simp [f, z, cis]] at hrem
  rw [hrem]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  have heq (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      ‖((1 - t) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc 0 1) t‖ =
        (‖x‖ ^ (n + 1) / (n.factorial : ℝ)) * (1 - t) ^ n := by
    have htf : t ≤ 1 := (uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num) ▸ ht).2
    have hfu : ‖f t‖ = 1 := by
      rw [show f t = Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) by
        simp only [f, z, Complex.ofReal_mul, mul_assoc]]
      exact Complex.norm_exp_I_mul_ofReal _
    have hz : ‖z‖ = ‖x‖ := by simp [z]
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hf (n + 1)).contDiffAt ht, hiter,
      norm_smul, norm_mul, norm_pow, hfu, hz, mul_one,
      Real.norm_of_nonneg (by positivity [sub_nonneg.mpr htf])]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) 1, sub_self, sub_zero, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

private theorem charge_taylor_limit {μ : ℕ → Measure Four} {ν : Measure Four}
    (h : ChargeMomentConvergence μ ν) (u : Four) (d : ℕ) :
    Integrable (fun p => cisTaylor d (dot4 u p)) ν ∧
      (∀ᶠ n in atTop, Integrable (fun p => cisTaylor d (dot4 u p)) (μ n)) ∧
      Tendsto (fun n => ∫ p, cisTaylor d (dot4 u p) ∂μ n) atTop
        (𝓝 (∫ p, cisTaylor d (dot4 u p) ∂ν)) := by
  let a (k : ℕ) : ℂ := ((k.factorial : ℝ)⁻¹ : ℝ) • Complex.I ^ k
  let f (k : ℕ) (p : Four) : ℂ := a k * ((dot4 u p ^ k : ℝ) : ℂ)
  have he (p : Four) : cisTaylor d (dot4 u p) = ∑ k ∈ Finset.range d, f k p := by
    simp only [cisTaylor, f, a, Complex.real_smul, mul_pow, Complex.ofReal_pow, mul_assoc]
  have hI {ρ : Measure Four} {k : ℕ} (hk : Integrable (fun p => dot4 u p ^ k) ρ) :
      Integrable (f k) ρ := (Complex.ofRealCLM.integrable_comp hk).const_mul _
  have hν (k : ℕ) := hI (charge_projected_moments h u k).1
  have hμ : ∀ᶠ n in atTop, ∀ k ∈ Finset.range d, Integrable (f k) (μ n) :=
    (Finset.range d).eventually_all.mpr fun k _ =>
      (charge_projected_moments h u k).2.1.mono fun _ hk => hI hk
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun k _ => hν k), hμ.mono fun _ hk => integrable_finsetSum _ hk,
    ?_⟩
  rw [integral_finsetSum _ (fun k _ => hν k)]
  apply Tendsto.congr' (hμ.mono fun n hn => (integral_finsetSum _ hn).symm)
  apply tendsto_finsetSum
  intro k _
  simp only [f, integral_const_mul, integral_complex_ofReal]
  exact ((Complex.continuous_ofReal.tendsto _).comp (charge_projected_moments h u k).2.2).const_mul _

private theorem charge_taylor_bound {ρ : Measure Four} [IsProbabilityMeasure ρ]
    (u : Four) {d : ℕ} (hd : 0 < d) (hT : Integrable (fun p => cisTaylor (2 * d) (dot4 u p)) ρ)
    (hM : Integrable (fun p => dot4 u p ^ (2 * d)) ρ) :
    dist (characteristic ρ u) (∫ p, cisTaylor (2 * d) (dot4 u p) ∂ρ) ≤
      (∫ p, dot4 u p ^ (2 * d) ∂ρ) / ((2 * d).factorial : ℝ) := by
  have hc : Continuous (fun p => cis (dot4 u p)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dot4 u)))
  have hI : Integrable (fun p => cis (dot4 u p)) ρ :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [cis, Complex.norm_exp_I_mul_ofReal])
  rw [dist_eq_norm, characteristic, ← integral_sub hI hT, ← integral_div]
  apply norm_integral_le_of_norm_le (hM.div_const _)
  refine ae_of_all _ fun p => ?_
  have hn : 2 * d - 1 + 1 = 2 * d := by omega
  have hb := cis_remainder (dot4 u p) (2 * d - 1)
  rw [hn, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by rw [pow_mul]; positivity)] at hb
  exact hb

/-- Pointwise convergence of the charge characteristic functions follows from
mixed moments and a Gaussian limit characteristic, also when it is degenerate. -/
theorem charge_characteristic_tendsto {μ : ℕ → Measure Four} {ν : Measure Four}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) [IsProbabilityMeasure ν]
    (c : Constants) (r : Amp)
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2))
    (h : ChargeMomentConvergence μ ν) (u : Four) :
    Tendsto (fun n => characteristic (μ n) u) atTop (𝓝 (characteristic ν u)) := by
  let M (d : ℕ) := (quadCharge c r u / 2) ^ d / (d.factorial : ℝ)
  have hM : Tendsto M atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial _).tendsto_atTop_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 4 := by positivity
  obtain ⟨d, hd, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hM.eventually_lt_const hp)).exists
  obtain ⟨hTν, hTμ, hT⟩ := charge_taylor_limit h u (2 * d)
  obtain ⟨hEν, hEμ, hE⟩ := charge_projected_moments h u (2 * d)
  have hEd :
      Tendsto (fun n => (∫ p, dot4 u p ^ (2 * d) ∂μ n) / ((2 * d).factorial : ℝ))
        atTop (𝓝 (M d)) := by
    simpa only [projected_even_normalized c r hν u d, M] using hE.div_const ((2 * d).factorial : ℝ)
  have hlimBound := charge_taylor_bound u hd hTν hEν
  rw [projected_even_normalized c r hν u d] at hlimBound
  have hMd : M d < ε / 2 := hsmall.trans (by linarith)
  filter_upwards [hTμ, hEμ, Metric.tendsto_nhds.mp hT (ε / 4) hp,
    hEd.eventually_lt_const hMd] with n htn hen ht he
  let _ : IsProbabilityMeasure (μ n) := hμ n
  have hbound := (charge_taylor_bound u hd htn hen).trans_lt he
  have hdist := dist_triangle4 (characteristic (μ n) u)
    (∫ p, cisTaylor (2 * d) (dot4 u p) ∂μ n)
    (∫ p, cisTaylor (2 * d) (dot4 u p) ∂ν) (characteristic ν u)
  rw [dist_comm (∫ p, cisTaylor (2 * d) (dot4 u p) ∂ν)] at hdist
  linarith only [hdist, hbound, ht, hlimBound, hsmall]

private abbrev ChargeHilbert := WithLp 2 Four

private theorem characteristic_coords (ρ : Measure Four) (t : ChargeHilbert) :
    charFun (ρ.map (WithLp.toLp 2)) t = characteristic ρ (WithLp.ofLp t) := by
  have hm : Continuous (WithLp.toLp 2 : Four → ChargeHilbert) :=
    WithLp.prod_continuous_toLp 2 _ _
  rw [charFun_apply, characteristic, integral_map hm.measurable.aemeasurable]
  · apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    simp only [cis, dot4, WithLp.prod_inner_apply, Real.inner_apply]
    congr 1
    rw [mul_comm Complex.I, mul_comm (WithLp.ofLp t).1 p.1, real_inner_comm]
  · exact (show Continuous (fun x : ChargeHilbert => Complex.exp (⟪x, t⟫_ℝ * Complex.I)) by
      fun_prop).aestronglyMeasurable

/-- The mixed-moment clause implies the full charge-law conclusion under a
Gaussian characteristic, with no invertibility condition on the covariance. -/
theorem weakMoments_of_charge_moments {μ : ℕ → Measure Four} {ν : Measure Four}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) [IsProbabilityMeasure ν]
    (c : Constants) (r : Amp)
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2))
    (h : ChargeMomentConvergence μ ν) : WeakMoments μ ν := by
  have hto : Continuous (WithLp.toLp 2 : Four → ChargeHilbert) :=
    WithLp.prod_continuous_toLp 2 _ _
  have hfrom : Continuous (WithLp.ofLp : ChargeHilbert → Four) :=
    WithLp.prod_continuous_ofLp 2 _ _
  let p (n : ℕ) : ProbabilityMeasure ChargeHilbert := ⟨(μ n).map (WithLp.toLp 2),
    (Measure.isProbabilityMeasure_map_iff hto.measurable.aemeasurable).mpr (hμ n)⟩
  let q : ProbabilityMeasure ChargeHilbert := ⟨ν.map (WithLp.toLp 2), inferInstance⟩
  have hweak : Tendsto p atTop (𝓝 q) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    change Tendsto (fun n => charFun ((μ n).map (WithLp.toLp 2)) t) atTop
      (𝓝 (charFun (ν.map (WithLp.toLp 2)) t))
    simp_rw [characteristic_coords]
    exact charge_characteristic_tendsto hμ c r hν h _
  refine ⟨fun f hf hfB => ?_, h⟩
  obtain ⟨B, hB⟩ := hfB
  let g : ChargeHilbert → ℝ := f ∘ WithLp.ofLp
  have hg : Continuous g := hf.comp hfrom
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g hg B
    (fun t => by
      change ‖f (WithLp.ofLp t)‖ ≤ B
      simpa only [Real.norm_eq_abs] using hB (WithLp.ofLp t))
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hweak G
  have map_integral (ρ : Measure Four) :
      (∫ t, G t ∂ρ.map (WithLp.toLp 2)) = ∫ x, f x ∂ρ := by
    rw [integral_map hto.measurable.aemeasurable G.continuous.aestronglyMeasurable]
    rfl
  change Tendsto (fun n => ∫ t, G t ∂(μ n).map (WithLp.toLp 2)) atTop
    (𝓝 (∫ t, G t ∂ν.map (WithLp.toLp 2))) at hG
  simpa only [map_integral] using hG

end QG.Scalar.Fields
