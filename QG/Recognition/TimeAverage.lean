import QG.Recognition.Fourier

/-! The symmetric time average isolates exactly the zero-energy projection. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {H : Hilbert}

def timeAverage (T : ℝ) (f : ℝ → ℂ) := (∫ t in Set.Icc (-T) T, f t) / (2 * T : ℂ)

def waveMean (hbar T e : ℝ) := timeAverage T fun t => forward hbar t e

theorem forwardNorm (hbar t e : ℝ) : ‖forward hbar t e‖ = 1 := by
  rw [forwardWave, waveNorm]

theorem duration (T : ℝ) (hT : 0 < T) : volume.real (Set.Icc (-T) T) = 2 * T := by
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

theorem waveMeanBound (hbar T : ℝ) (hT : 0 < T) (e : ℝ) : ‖waveMean hbar T e‖ ≤ 1 := by
  rw [waveMean, timeAverage, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hT, div_le_iff₀ (by positivity)]
  have he := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Icc (-T) T) (f := fun t => forward hbar t e) (C := 1)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun t _ => (forwardNorm _ _ _).le)
  rwa [duration _ hT] at he

theorem waveMeanLimit (hp : 0 < hbar) (e : ℝ) :
    Tendsto (fun T => waveMean hbar T e) atTop (𝓝 (ind {0} e)) := by
  by_cases he : e = 0
  · subst e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp [ind, waveMean, timeAverage, forward, duration _ hT, Complex.real_smul,
      hT.ne']
  rw [ind, Set.indicator_of_notMem (show e ∉ ({0} : Set ℝ) from he)]
  let c := -Complex.I * (e / (hbar : ℂ))
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (div_ne_zero (Complex.ofReal_ne_zero.mpr he) (Complex.ofReal_ne_zero.mpr hp.ne'))
  have hm (t : ℝ) : forward hbar t e = Complex.exp (c * t) := by
    unfold forward c
    push_cast
    congr 1
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have htop : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop two_pos
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 2 / ‖c‖)).div_atTop htop)
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [waveMean, timeAverage, hm, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -T ≤ T by linarith), integral_exp_mul_complex hc,
    norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  gcongr
  apply (norm_sub_le _ _).trans
  rw [← hm, ← hm, forwardNorm, forwardNorm]
  norm_num

theorem waveMeanIntegral (hp : 0 < hbar) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun T => timeAverage T (fun t => ∫ e, forward hbar t e ∂μ)) atTop
      (𝓝 (∫ e, ind {0} e ∂μ)) := by
  have hf : StronglyMeasurable (Function.uncurry (forward hbar)) := by
    have hc : Continuous (Function.uncurry (forward hbar)) := by
      unfold Function.uncurry forward
      fun_prop
    exact hc.stronglyMeasurable
  have he (T : ℝ) : timeAverage T (fun t => ∫ e, forward hbar t e ∂μ) =
      ∫ e, waveMean hbar T e ∂μ := by
    have hi : Integrable (Function.uncurry (forward hbar))
        ((volume.restrict (Set.Icc (-T) T)).prod μ) :=
      Integrable.of_bound hf.aestronglyMeasurable 1
        (ae_of_all _ fun p => (forwardNorm _ p.1 p.2).le)
    unfold waveMean timeAverage
    rw [integral_integral_swap hi, integral_div]
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1) _ _ (integrable_const _)
    (ae_of_all _ (waveMeanLimit hp))
  · refine Eventually.of_forall fun T => ?_
    have hm := hf.integral_prod_left (μ := volume.restrict (Set.Icc (-T) T))
    exact (hm.div stronglyMeasurable_const).aestronglyMeasurable
  · exact (eventually_gt_atTop 0).mono fun T hT => ae_of_all _ (waveMeanBound hbar T hT)

variable (D : Dynamics H hbar)

def autocorrelation (v : H.E) (t : ℝ) := ⟪v, D.S.act (.wait t) v⟫_ℂ

theorem diagonalAverage (v : H.E) :
    Tendsto (fun T => timeAverage T (autocorrelation D v)) atTop
      (𝓝 ⟪v, D.energy.P {0} v⟫_ℂ) := by
  let := D.energy.finite v
  have he : autocorrelation D v = fun t => ∫ e, forward hbar t e ∂D.energy.law v := by
    ext t
    rw [autocorrelation, D.wait, boundedDiag _ (forwardBB _ _)]
  rw [he, ← boundedInd D.energy (measurableSet_singleton (0 : ℝ)),
    boundedDiag _ (indBB (measurableSet_singleton (0 : ℝ)))]
  exact waveMeanIntegral D.S.hbar_pos (D.energy.law v)

theorem crossAverage (hc : ∀ v, Continuous fun t => D.S.act (.wait t) v) (v w : H.E) :
    Tendsto (fun T => timeAverage T fun t => ⟪v, D.S.act (.wait t) w⟫_ℂ) atTop
      (𝓝 ⟪v, D.energy.P {0} w⟫_ℂ) := by
  have hp (U : Op H) : ⟪v, U w⟫_ℂ =
      (⟪v + w, U (v + w)⟫_ℂ - ⟪v - w, U (v - w)⟫_ℂ -
        Complex.I * (⟪v + Complex.I • w, U (v + Complex.I • w)⟫_ℂ -
          ⟪v - Complex.I • w, U (v - Complex.I • w)⟫_ℂ)) / 4 := by
    simp only [map_add, map_sub, map_smul]
    exact polarPair _ _ _ _
  rw [hp]
  apply (((diagonalAverage D (v + w)).sub (diagonalAverage D (v - w))).sub
    (((diagonalAverage D (v + Complex.I • w)).sub (diagonalAverage D (v - Complex.I • w))).const_mul
      Complex.I)).div_const (4 : ℂ) |>.congr
  intro T
  have hi (x : H.E) : Integrable (autocorrelation D x) (volume.restrict (Set.Icc (-T) T)) :=
    (continuous_const.inner (𝕜 := ℂ) (hc x)).integrableOn_Icc
  have he (t : ℝ) : ⟪v, D.S.act (.wait t) w⟫_ℂ =
      (autocorrelation D (v+w) t - autocorrelation D (v-w) t -
       Complex.I * (autocorrelation D (v + Complex.I • w) t -
         autocorrelation D (v - Complex.I • w) t)) / 4 :=
    hp (D.S.act (.wait t)).toLinearIsometry.toContinuousLinearMap
  simp only [timeAverage, he, integral_div]
  have hi' (x y : H.E) : Integrable (fun t => autocorrelation D x t - autocorrelation D y t)
      (volume.restrict (Set.Icc (-T) T)) := (hi x).sub (hi y)
  rw [integral_sub (hi' _ _) ((hi' _ _).const_mul _), integral_const_mul,
    integral_sub (hi _) (hi _), integral_sub (hi _) (hi _)]
  ring

end QG.Recognition
