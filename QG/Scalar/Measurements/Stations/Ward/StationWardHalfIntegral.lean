import QG.Scalar.Measurements.Stations.Ward.StationWardHalf

/-! The positive half-weight norm as a Stieltjes integral. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Boson
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationWardHalf_scalar {a : ℝ} (ha : 0 < a) {v : ℝ} (hv : 0 ≤ v) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((a/(a+t))^2*v)) = ENNReal.ofReal (a*v) := by
  let g (x : ℝ) := (a^2*v) * x ^ (-2:ℝ)
  have hComp (t : ℝ) : g (t+a) = (a/(a+t))^2*v := by
    change a^2*v*(t+a)^(-2:ℝ) = _
    rw [add_comm t a, show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast,
      zpow_neg, div_pow, div_eq_mul_inv]
    ac_rfl
  have hSet : (fun t : ℝ => t+a) ⁻¹' Ioi a = Ioi 0 := by
    ext t
    simp
  have hPower : (-2:ℝ) < -1 := by norm_num
  have hInt : IntegrableOn g (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt hPower ha).const_mul _
  have hMP := measurePreserving_add_right (volume : Measure ℝ) a
  have hEmb := (MeasurableEquiv.addRight a).measurableEmbedding
  have hShiftInt := (hMP.integrableOn_comp_preimage hEmb).2 hInt
  have hCompEq : g ∘ (fun t => t+a) = (fun t => (a/(a+t))^2*v) := funext hComp
  rw [hSet, hCompEq] at hShiftInt
  have hShift := hMP.setIntegral_preimage_emb hEmb g (Ioi a)
  rw [hSet] at hShift
  have hEval : (∫ t in Ioi (0:ℝ), (a/(a+t))^2*v) = ∫ x in Ioi a, g x := by
    simpa only [Function.comp_apply, hComp] using hShift
  rw [← ofReal_integral_eq_lintegral_ofReal hShiftInt
    (Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) hv), hEval]
  congr 1
  dsimp only [g]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hPower ha]
  norm_num [Real.rpow_neg_one]
  field_simp [ha.ne']

theorem stationWardHalfIntegral {f : RealFrameAmbient} (hf : StationWardDomain f) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (∫ p : Space3,
      ((1+‖p‖)/(1+‖p‖+t))^2 * ‖f p‖^2)) =
      ENNReal.ofReal (‖stationWardUp f‖^2) := by
  let A (p : Space3) := 1 + ‖p‖
  let F (t : ℝ) (p : Space3) := (A p/(A p+t))^2 * ‖f p‖^2
  have hA (p : Space3) : 0 < A p := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg p)
  have hAM : Measurable A := measurable_const.add measurable_norm
  have hfM : Measurable (f : Space3 → RealFrameFibre) := (Lp.stronglyMeasurable f).measurable
  have hFM : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hNonneg (t : ℝ) (p : Space3) : 0 ≤ F t p :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hInt (t : ℝ) (ht : 0 < t) : Integrable (F t) (volume : Measure Space3) := by
    refine ((Lp.memLp f).integrable_norm_pow (by decide)).mono'
      ((hFM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    have hDen := add_pos (hA p) ht
    have hRatio : A p/(A p+t) ≤ 1 := (div_le_one hDen).2 (le_add_of_nonneg_right ht.le)
    have hSq : (A p/(A p+t))^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg (hA p).le hDen.le) hRatio 2
    rw [Real.norm_of_nonneg (hNonneg t p)]
    exact mul_le_of_le_one_left (sq_nonneg _) hSq
  have hNorm : ‖stationWardUp f‖^2 = ∫ p : Space3, ‖stationWardUp f p‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) (stationWardUp f) (stationWardUp f))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      change RCLike.re ⟪stationWardUp f p, stationWardUp f p⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖stationWardUp f p‖ : ℝ) : ℂ)^2).re = _
      rw [← Complex.ofReal_pow, Complex.ofReal_re])
  change (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (∫ p : Space3, F t p)) = _
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ p : Space3, ENNReal.ofReal (F t p) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ofReal_integral_eq_lintegral_ofReal (hInt t ht) (Filter.Eventually.of_forall (hNonneg t))
    _ = ∫⁻ p : Space3, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (F t p) :=
      lintegral_lintegral_swap hFM.ennreal_ofReal.aemeasurable
    _ = ∫⁻ p : Space3, ENNReal.ofReal (‖stationWardUp f p‖^2) := by
      apply lintegral_congr_ae
      filter_upwards [stationWardUp_apply hf] with p hp
      change (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((A p/(A p+t))^2 * ‖f p‖^2)) = _
      rw [stationWardHalf_scalar (hA p) (sq_nonneg ‖f p‖), hp, norm_smul, mul_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hA p).le]
    _ = _ := by
      rw [hNorm]
      exact (ofReal_integral_eq_lintegral_ofReal
        ((Lp.memLp (stationWardUp f)).integrable_norm_pow (by decide))
        (Filter.Eventually.of_forall fun p => sq_nonneg ‖stationWardUp f p‖)).symm

end QG.Scalar.Measurements.Stations
