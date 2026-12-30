import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierLocalProduct

/-! The localized Cauchy norms and unchanged derivatives on the buffered chart. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

theorem carrierCutDerivative_weighted_memLp {p : Space3} (β : ContDiffBump p)
    (s : ℕ) (q : ℝ≥0∞) (i : Axis) :
    MemLp (weightedMode s (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β))) 0)
      q volume := by
  have hm : Measurable (carrierCutDerivative i (carrierBumpFourier β)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)).measurable.mul
      (carrierBumpFourier β).continuous.measurable
  refine (carrierBumpFourier_weighted_memLp β (s+1) q).mono
    (weightedMode_measurable (spatialCutMode_measurable hm 0).aestronglyMeasurable)
    (.of_forall fun k => ?_)
  simp only [norm_weightedMode, spatialCutMode, ite_true, carrierCutDerivative, norm_mul,
    Complex.norm_I, one_mul, auxModeWeight, Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, Real.sqrt_one, Complex.norm_real]
  rw [pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (QG.Geometry.bracket_pos k).le s)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    ‖k i‖ ≤ ‖k‖ := by
      exact PiLp.norm_apply_le k i
    _ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)

theorem carrierCutDerivative_integrable {p : Space3} (β : ContDiffBump p) (i : Axis) :
    Integrable (carrierCutDerivative i (carrierBumpFourier β)) := by
  have he : weightedMode 0 (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β))) 0 =
      carrierCutDerivative i (carrierBumpFourier β) := by
    funext k
    simp [weightedMode, auxModeWeight, spatialCutMode]
  exact memLp_one_iff_integrable.mp (he ▸ carrierCutDerivative_weighted_memLp β 0 1 i)

/-- Localization spends bounded Fourier moments of the fixed cutoff and
keeps both slow velocity estimates uniform in the carrier frequency. -/
theorem CarrierSlowBound.localCarrierMode {p : Space3} (β : ContDiffBump p)
    {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2) {Q : ℝ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) {d : ℝ≥0∞} (h : CarrierSlowBound Q q f d) :
    CarrierSlowBound Q q (localCarrierMode (carrierBumpFourier β) f)
      (max ((‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (3 * (2 : ℝ)^45)) *
          modeSourceNorm 46 1 (spatialCutMode (carrierBumpFourier β)))
        (normalizedProductConstant 44 * modeSourceNorm 44 1 (spatialCutMode (carrierBumpFourier β))) * d) := by
  let χ := carrierBumpFourier β
  have hχ := χ.continuous.measurable
  obtain ⟨hd, hm⟩ := carrierSlowBound_iff.mp h
  rw [carrierSlowBound_iff]
  constructor
  · refine (carrierDividedMode_spatialCut 45 Q hχ hf hq).trans ?_
    rw [← spatialCutMode_norm, ← mul_assoc]
    exact mul_le_mul' (le_max_left _ _) hd
  · rw [carrierMeanMode_localCarrierMode]
    refine (localCarrierMode_L1_right hq hχ (carrierMeanMode_measurable hf)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' (le_max_right _ _) hm

/-- The localized modulated gradient is bounded by a convolution of the
genuine gradient and the ordinary derivative of the spatial cutoff. -/
theorem localCarrierMode_modulatedDerivative_bound {p : Space3} (β : ContDiffBump p)
    (Q : ℝ) (i : Axis) {f : ModeDensity} {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2)
    (hf : ∀ l, Measurable (f l)) (hF : modeSourceNorm 45 1 f < ∞) :
    let χ := carrierBumpFourier β
    modeSourceNorm 45 q (phaseModeDerivative Q i (localCarrierMode χ f)) ≤
      normalizedProductConstant 45 *
        (modeSourceNorm 45 1 f * modeSourceNorm 45 q (spatialCutMode (carrierCutDerivative i χ)) +
          modeSourceNorm 45 1 (spatialCutMode χ) * modeSourceNorm 45 q (phaseModeDerivative Q i f)) := by
  let χ := carrierBumpFourier β
  have hχ := χ.continuous.measurable
  have hm : Measurable (carrierCutDerivative i χ) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)).measurable.mul hχ
  have hD := phaseModeDerivative_measurable Q i hf
  have hFn := (modeSourceNorm_phaseModeDerivative_le Q i 44 hf).trans_lt
    (ENNReal.mul_lt_top enorm_lt_top hF)
  obtain ⟨hFI, _⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) hF
  obtain ⟨hDI, _⟩ := modeSourceNorm_L1_integrable (fun l => (hD l).aestronglyMeasurable) hFn
  change modeSourceNorm 45 q _ ≤ _
  rw [modeSourceNorm_congr_ae (localCarrierMode_modulatedDerivative Q i χ.integrable
    (carrierCutDerivative_integrable β i) hFI hDI)]
  have hq' : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  refine (modeSourceNorm_add_le 45 hq' _ _).trans ?_
  rw [mul_add]
  exact add_le_add (localCarrierMode_L1_left hq hm hf) (localCarrierMode_L1_right hq hχ hD)

/-- The physical first spatial derivatives on the inner ball are exactly
the original ones on every phase. -/
theorem evalMode_localCarrierMode_modulatedDerivative_eq {p : Space3} (β : ContDiffBump p)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (hF : modeSourceNorm 45 1 f < ∞)
    (Q t : ℝ) (i : Axis) {x : Space3} (hx : x ∈ Metric.ball p β.rIn) :
    evalMode Q (phaseModeDerivative Q i (localCarrierMode (carrierBumpFourier β) f)) t x =
      evalMode Q (phaseModeDerivative Q i f) t x := by
  let χ := carrierBumpFourier β
  have hχ := χ.continuous.measurable
  have hG : modeSourceNorm 45 1 (localCarrierMode χ f) < ∞ := by
    refine (localCarrierMode_L1_left (Or.inl rfl) hχ hf).trans_lt ?_
    rw [spatialCutMode_norm]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top hF (carrierBumpFourier_weighted_memLp β 45 1).eLpNorm_lt_top)
  have hGm := localCarrierMode_measurable hχ hf
  rw [← fderiv_evalMode_apply_axis Q t x i hGm (phaseFrequencyIntegrable_of_modeNorm hGm hG)
    (phaseFrequency_firstMoment Q hGm ((modeSourceNorm_order_mono (by decide : 1 ≤ 45) 1 _).trans_lt hG)),
    ← fderiv_evalMode_apply_axis Q t x i hf (phaseFrequencyIntegrable_of_modeNorm hf hF)
    (phaseFrequency_firstMoment Q hf ((modeSourceNorm_order_mono (by decide : 1 ≤ 45) 1 _).trans_lt hF))]
  have he : evalMode Q (localCarrierMode χ f) t =ᶠ[𝓝 x] evalMode Q f t := by
    filter_upwards [β.eventuallyEq_one_of_mem_ball hx] with y hy
    rw [evalMode_localCarrierMode β hf hF Q t y]
    simp [hy]
  exact congrArg (fun L : Space3 →L[ℝ] ℂ => L (axis i)) (he.fderiv (𝕜 := ℝ)).eq_of_nhds

end QG.Scalar.Geometry.AuxiliaryPrice
