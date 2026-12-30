import QG.Scalar.BlackHoles.Barriers.RadialWaves.Iteration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! A basis for the radial Volterra equation that is regular at zero
frequency. The free basis is cosine and the continuous sine quotient. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

def thresholdCos (k x : ℝ) : ℝ := Real.cos (k*x)

def thresholdSin (k x : ℝ) : ℝ := x * Real.sinc (k*x)

theorem thresholdSin_eq {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    thresholdSin k x = Real.sin (k*x)/k := by
  by_cases hx : x = 0
  · simp [thresholdSin,hx]
  rw [thresholdSin,Real.sinc_of_ne_zero (mul_ne_zero hk hx)]
  field_simp

theorem thresholdSin_hasDerivAt (k x : ℝ) :
    HasDerivAt (thresholdSin k) (thresholdCos k x) x := by
  by_cases hk : k = 0
  · subst k
    rw [show thresholdSin 0 = id by ext y; simp [thresholdSin]]
    simpa [thresholdCos] using hasDerivAt_id x
  rw [show thresholdSin k = fun y => Real.sin (k*y)/k from funext (thresholdSin_eq hk)]
  simpa [thresholdCos, hk] using (((hasDerivAt_id' x).const_mul k).sin).div_const k

theorem thresholdCos_hasDerivAt (k x : ℝ) :
    HasDerivAt (thresholdCos k) (-k^2 * thresholdSin k x) x := by
  by_cases hk : k = 0
  · subst k
    rw [show thresholdCos 0 = fun _ => 1 by ext y; simp [thresholdCos]]
    simpa using hasDerivAt_const x (1:ℝ)
  refine (((hasDerivAt_id' x).const_mul k).cos).congr_deriv ?_
  rw [thresholdSin_eq hk]
  field_simp

theorem threshold_free_wronskian (k x : ℝ) :
    thresholdCos k x ^ 2 + k^2 * thresholdSin k x ^ 2 = 1 := by
  by_cases hk : k = 0
  · simp [hk,thresholdCos]
  rw [thresholdSin_eq hk,thresholdCos, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk)]
  exact Real.cos_sq_add_sin_sq _

/-- Variation of constants in the regular free basis. -/
def thresholdKernel (V : ℝ → ℝ) (k : ℝ) (_ : ℂ) (x : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  let C := (thresholdCos k x : ℂ)
  let S := (thresholdSin k x : ℂ)
  let f := C*q.1 + S*q.2
  (-S * (V x : ℂ) * f,C * (V x : ℂ) * f)

def thresholdEnvelope (V : ℝ → ℝ) (x : ℝ) : ℝ := |V x| * (1+|x|)^2

theorem thresholdKernel_on {V : ℝ → ℝ} (hV : Continuous V)
    (hM : Integrable (thresholdEnvelope V)) (k : ℝ) :
    KernelOn (thresholdKernel V k) univ (thresholdEnvelope V) := by
  refine ⟨isOpen_univ, ?_, hM, fun x => by unfold thresholdEnvelope; positivity, ?_, ?_, ?_, ?_⟩
  · unfold thresholdEnvelope
    fun_prop
  · intro _ _ x q
    have hC : ‖(thresholdCos k x : ℂ)‖ ≤ 1 := by
      simpa only [thresholdCos,Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one (k*x)
    have hS : ‖(thresholdSin k x : ℂ)‖ ≤ |x| := by
      rw [thresholdSin,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hF : ‖(thresholdCos k x : ℂ)*q.1+(thresholdSin k x : ℂ)*q.2‖ ≤ (1+|x|)*‖q‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_mul,norm_mul,add_mul]
        exact add_le_add (mul_le_mul hC (norm_fst_le _) (norm_nonneg _) zero_le_one)
          (mul_le_mul hS (norm_snd_le _) (norm_nonneg _) (abs_nonneg _)))
    unfold thresholdKernel
    apply norm_prod_le_iff.mpr
    dsimp only
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    have hbound {a : ℝ} (ha : a ≤ 1+|x|) :
        a * |V x| * ‖(thresholdCos k x : ℂ)*q.1+(thresholdSin k x : ℂ)*q.2‖ ≤
          thresholdEnvelope V x * ‖q‖ := calc
      _ ≤ ((1+|x|)*|V x|)*((1+|x|)*‖q‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hF (norm_nonneg _) (by positivity)
      _ = _ := by unfold thresholdEnvelope; ring
    rw [Complex.norm_real,Real.norm_eq_abs] at hS hC
    exact ⟨hbound (hS.trans (le_add_of_nonneg_left zero_le_one)),
      hbound (hC.trans (le_add_of_nonneg_right (abs_nonneg x)))⟩
  · intro _ _ f hf
    unfold thresholdKernel thresholdCos thresholdSin
    fun_prop
  · intro _ _ _ f hf
    unfold thresholdKernel
    fun_prop
  · intro _ _ x a y hy
    have h₁ : HasSum (fun n => (a n).1) y.1 :=
      hy.map (ContinuousLinearMap.fst ℂ ℂ ℂ) continuous_fst
    have h₂ : HasSum (fun n => (a n).2) y.2 :=
      hy.map (ContinuousLinearMap.snd ℂ ℂ ℂ) continuous_snd
    let C := (thresholdCos k x : ℂ)
    let S := (thresholdSin k x : ℂ)
    have hF := (h₁.mul_left C).add (h₂.mul_left S)
    exact (hF.mul_left (-S * (V x : ℂ))).prodMk (hF.mul_left (C * (V x : ℂ)))

def thresholdDatum (k : ℝ) : ℂ × ℂ := (1,Complex.I*(k : ℂ))

theorem thresholdDatum_norm {k : ℝ} (hk : |k| ≤ 1) : ‖thresholdDatum k‖ ≤ 1 := by
  apply norm_prod_le_iff.mpr
  exact ⟨by simp [thresholdDatum],by simpa [thresholdDatum, norm_mul, Real.norm_eq_abs] using hk⟩

def thresholdPair (V : ℝ → ℝ) (k x : ℝ) : ℂ × ℂ :=
  seriesWave (thresholdKernel V k) (thresholdDatum k) 0 x

private theorem thresholdKernel_tendsto {V : ℝ → ℝ} {k₀ x : ℝ} {q₀ : ℂ × ℂ}
    {q : ℝ → ℂ × ℂ} (hq : Tendsto q (𝓝 k₀) (𝓝 q₀)) :
    Tendsto (fun k => thresholdKernel V k 0 x (q k)) (𝓝 k₀)
      (𝓝 (thresholdKernel V k₀ 0 x q₀)) := by
  have hc : Continuous (fun k : ℝ => (thresholdCos k x : ℂ)) := by unfold thresholdCos; fun_prop
  have hs : Continuous (fun k : ℝ => (thresholdSin k x : ℂ)) := by unfold thresholdSin; fun_prop
  have hF := (hc.continuousAt.tendsto.mul (continuous_fst.continuousAt.tendsto.comp hq)).add
    (hs.continuousAt.tendsto.mul (continuous_snd.continuousAt.tendsto.comp hq))
  exact ((hs.continuousAt.tendsto.neg.mul_const (V x : ℂ)).mul hF).prodMk_nhds
    ((hc.continuousAt.tendsto.mul_const (V x : ℂ)).mul hF)

/-- The actual Volterra data have a continuous zero-frequency limit in
the product norm at every fixed tortoise coordinate. -/
theorem thresholdPair_continuousAt_zero {V : ℝ → ℝ} (hV : Continuous V)
    (hM : Integrable (thresholdEnvelope V)) (x : ℝ) :
    ContinuousAt (fun k => thresholdPair V k x) 0 := by
  let M := thresholdEnvelope V
  have hK (k : ℝ) := thresholdKernel_on hV hM k
  have hzero : (0:ℂ) ∈ (univ : Set ℂ) := mem_univ _
  have hb : ∀ᶠ k : ℝ in 𝓝 (0:ℝ), ‖thresholdDatum k‖ ≤ 1 := by
    filter_upwards [(continuous_abs.continuousAt (x := (0:ℝ))).eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with k hk
    exact thresholdDatum_norm (le_of_lt hk)
  have hb₀ : ‖thresholdDatum 0‖ ≤ 1 := thresholdDatum_norm (by norm_num)
  have hpart (n : ℕ) (x : ℝ) :
      Tendsto (fun k => iterateWave (thresholdKernel V k) (thresholdDatum k) n 0 x)
        (𝓝 (0:ℝ)) (𝓝 (iterateWave (thresholdKernel V 0) (thresholdDatum 0) n 0 x)) := by
    induction n generalizing x with
    | zero =>
      exact (by unfold thresholdDatum; fun_prop : Continuous thresholdDatum).continuousAt.tendsto
    | succ n ih =>
      simp only [iterateWave]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t => M t * majorant M n t) ?_ ?_
        (majorant_integrable (hK 0).cont hM (hK 0).nonneg n).integrableOn ?_
      · exact hb.mono fun k hk => ((hK k).continuous 0 hzero
          (iterate_continuous (hK k) hk hzero n)).aestronglyMeasurable
      · exact hb.mono fun k hk => .of_forall fun t => ((hK k).bound 0 hzero t _).trans
          (mul_le_mul_of_nonneg_left (iterate_bound (hK k) hk hzero n t) ((hK k).nonneg t))
      · exact .of_forall fun t => thresholdKernel_tendsto (ih t)
  unfold thresholdPair seriesWave
  exact tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (∫ t, M t)) (fun n => hpart n x)
    (hb.mono fun k hk n => iterate_uniform (hK k) hk hzero n x)

end QG.Scalar.Barriers
