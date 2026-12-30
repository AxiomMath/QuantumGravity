import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialMomentWindow
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 900000

private abbrev T := initialMomentPeriod
private theorem hT : 0 < T := by unfold T initialMomentPeriod; positivity

private theorem cis_int_period (l : ℤ) (t : ℝ) :
    cis (-(l : ℝ) * (t + T)) = cis (-(l : ℝ) * t) := by
  have hPeriod : cis (-(l : ℝ) * T) = 1 := by
    unfold cis T initialMomentPeriod
    convert Complex.exp_int_mul_two_pi_mul_I (-l) using 2
    push_cast
    ring
  rw [mul_add]
  calc
    _ = cis (-(l : ℝ) * t) * cis (-(l : ℝ) * T) := by
      simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
    _ = _ := by rw [hPeriod, mul_one]

private theorem twoPeriod_integral {g : ℝ → ℂ} (hg : Function.Periodic g T)
    (hW : Integrable (fun t => (initialPhaseWindow t : ℂ) * g t)) :
    (∫ t, (initialPhaseWindow t : ℂ) * g t) = ∫ t in 0..T, g t := by
  let w := fun t => (initialPhaseWindow t : ℂ) * g t
  have hsupport : Function.support w ⊆ Ioc 0 (2 * T) := by
    intro t ht
    have hn : w t ≠ 0 := ht
    exact ⟨lt_of_not_ge (fun hh => hn (by simp [w, initialPhaseWindow_zero_of_nonpos hh])),
      le_of_not_gt (fun hh => hn (by simp [w, initialPhaseWindow_zero_of_ge hh.le]))⟩
  have hshift : (∫ t in 0..T, w (t + T)) = ∫ t in T..(2 * T), w t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, two_mul]
  have hWs : Integrable (fun t => w (t + T)) :=
    (measurePreserving_add_right volume T).integrable_comp_of_integrable hW
  change (∫ t, w t) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupport,
    ← intervalIntegral.integral_add_adjacent_intervals (hW.intervalIntegrable (a := 0) (b := T))
      (hW.intervalIntegrable (a := T) (b := 2 * T)), ← hshift,
    ← intervalIntegral.integral_add hW.intervalIntegrable hWs.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT.le] at ht
  simp only [w, hg t, ← add_mul, ← Complex.ofReal_add, initialPhaseWindow_add_period ht.1 ht.2,
    Complex.ofReal_one, one_mul]

private theorem harmonic_window_formula {f : Periodic}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : Function.Periodic f T) (h : Rapid f)
    (l : ℤ) (k : Space3) :
    ScalarModel.harmonic f l k = ((auxFourierNormalization : ℂ) / (T : ℂ)) *
      (𝓕 (initialWindowedProfile hf h)) (WithLp.toLp 2 (T⁻¹ • ((l : ℝ), k))) := by
  let z : WithLp 2 ScalarModel.Four := WithLp.toLp 2 (T⁻¹ • ((l : ℝ), k))
  let S := initialWindowedProfile hf h
  let L (p : ScalarModel.Four) : ℂ := (Real.fourierChar (-⟪WithLp.toLp 2 p,z⟫_ℝ) : ℂ) * S (WithLp.toLp 2 p)
  have hInt : Integrable L := by
    have hBase : Integrable (⇑S) (volume : Measure (WithLp 2 ScalarModel.Four)) := S.integrable
    have hS : Integrable (fun x => (Real.fourierChar (-⟪x,z⟫_ℝ) : ℂ) * S x) := by
      refine hBase.norm.mono' ?_ (.of_forall fun x => ?_)
      · have hc : Continuous (fun x : WithLp 2 ScalarModel.Four => (Real.fourierChar (-⟪x,z⟫_ℝ) : ℂ)) := by
          simp only [Real.fourierChar_apply]
          fun_prop
        exact (hc.mul S.continuous).aestronglyMeasurable
      · simp only [norm_mul, Circle.norm_coe, one_mul, le_refl]
    exact ((WithLp.volume_preserving_toLp ℝ Space3).integrable_comp_emb
      (MeasurableEquiv.toLp 2 ScalarModel.Four).measurableEmbedding).mpr hS
  have hCharacter (t : ℝ) (x : Space3) :
      (Real.fourierChar (-⟪WithLp.toLp 2 ((t, x) : ScalarModel.Four),z⟫_ℝ) : ℂ) =
        cis (-(l : ℝ) * t) * cis (-⟪k,x⟫_ℝ) := by
    have hInner : T * (-⟪WithLp.toLp 2 ((t,x) : ScalarModel.Four),z⟫_ℝ) =
        -(l : ℝ) * t + -⟪k,x⟫_ℝ := by
      change T * (-(inner ℝ t (T⁻¹ * (l : ℝ)) + ⟪x,T⁻¹ • k⟫_ℝ)) = _
      rw [Real.inner_apply, real_inner_smul_right, real_inner_comm x k]
      field_simp [hT.ne']
      ring
    rw [Real.fourierChar_apply, ← show T = 2 * Real.pi from rfl, hInner]
    simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
    congr 1 <;> rw [mul_comm]
  let g (t : ℝ) := cis (-(l : ℝ) * t) * ∫ x, cis (-⟪k,x⟫_ℝ) * (f t x : ℂ)
  have hg : Function.Periodic g T := by intro t; simp only [g, cis_int_period, hp t]
  have hFiber (t : ℝ) : (∫ x, L (t,x)) = (initialPhaseWindow t : ℂ) * g t := by
    simp only [L, hCharacter, S, initialWindowedProfile_apply, Complex.ofReal_mul, g, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x => by ring
  have hW : Integrable (fun t => (initialPhaseWindow t : ℂ) * g t) := by
    simpa only [← hFiber] using hInt.integral_prod_left
  have hFour : (𝓕 S) z = ∫ t, (initialPhaseWindow t : ℂ) * g t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← (WithLp.volume_preserving_toLp ℝ Space3).integral_comp'
      (f := MeasurableEquiv.toLp 2 ScalarModel.Four)
      (fun v => (Real.fourierChar (-⟪v,z⟫_ℝ) : ℂ) * S v)]
    change (∫ p, L p ∂((volume : Measure ℝ).prod (volume : Measure Space3))) = _
    rw [integral_prod L hInt]
    simp only [hFiber]
  have hTrans (t : ℝ) : cis (-(l : ℝ) * t) * transform (f t) k =
      (auxFourierNormalization : ℂ) * g t := by
    unfold transform g
    rw [mul_left_comm]
    simp only [cis, Complex.ofReal_neg, mul_neg, neg_mul]
    rfl
  change harmonic f l k = _ * (𝓕 S) z
  rw [hFour, twoPeriod_integral hg hW, ScalarModel.harmonic]
  simp_rw [hTrans, intervalIntegral.integral_const_mul]
  ring

open private spatialLoss spatialLoss_nonneg spatialLoss_memLp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget

/-- A fixed smooth rapid periodic profile has both modal prices at every
order. The measure is counting measure on harmonics and Lebesgue measure in
the spatial frequency. Only finiteness at the fixed profile is asserted. -/
theorem rapid_periodic_harmonic_prices {f : Periodic}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : Function.Periodic f T)
    (h : Rapid f) (s : ℕ) :
    modeSourceNorm s 1 (harmonic f) < (∞ : ℝ≥0∞) ∧
      modeSourceNorm s 2 (harmonic f) < (∞ : ℝ≥0∞) := by
  let F := 𝓕 (initialWindowedProfile hf h)
  let d := ‖(auxFourierNormalization : ℂ) / (T : ℂ)‖
  let N := 2 * (s + 2) + 2
  let M := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F
  let C := d * (1 + T) ^ N * M
  have hT₀ : 0 ≤ T := hT.le
  have hM : 0 ≤ M := by
    unfold M
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  have hC : 0 ≤ C := by unfold C d; positivity
  have hmeas := carrier_harmonic_measurable hf.continuous
  refine developedSource_prices_finite_of_weightedL2 s hmeas
    (ENNReal.mul_lt_top (b := eLpNorm spatialLoss 2 volume) ENNReal.ofReal_lt_top
      spatialLoss_memLp.eLpNorm_lt_top) (B := ENNReal.ofReal C * eLpNorm spatialLoss 2 volume) fun l => ?_
  rw [← show ‖C‖ₑ = ENNReal.ofReal C by rw [← ofReal_norm, Real.norm_of_nonneg hC],
    ← eLpNorm_const_smul]
  refine eLpNorm_mono (weightedMode_measurable (hmeas l).aestronglyMeasurable) fun k => ?_
  let z : WithLp 2 ScalarModel.Four := WithLp.toLp 2 (T⁻¹ • ((l : ℝ), k))
  let A := (1 + T) * (1 + ‖z‖)
  have hA : 0 ≤ A := by unfold A; positivity
  have hz₁ : ‖(l : ℝ)‖ ≤ T * ‖z‖ := by
    have hh := WithLp.norm_fst_le (α := ℝ) z
    change ‖T⁻¹ • (l : ℝ)‖ ≤ ‖z‖ at hh
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT₀), ← div_eq_inv_mul] at hh
    simpa only [mul_comm] using (div_le_iff₀ hT).mp hh
  have hz₂ : ‖k‖ ≤ T * ‖z‖ := by
    have hh := WithLp.norm_snd_le (α := ℝ) z
    change ‖T⁻¹ • k‖ ≤ ‖z‖ at hh
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT₀), ← div_eq_inv_mul] at hh
    simpa only [mul_comm] using (div_le_iff₀ hT).mp hh
  have ha₀ : 1 + T * ‖z‖ ≤ A := by dsimp [A]; nlinarith [norm_nonneg z]
  have hs₁ : 1 + ‖(l : ℝ)‖ ≤ A := (add_le_add le_rfl hz₁).trans ha₀
  have hs₂ : 1 + ‖k‖ ≤ A := (add_le_add le_rfl hz₂).trans ha₀
  have hL : Real.sqrt (1 + (l : ℝ) ^ 2) ≤ A := by
    refine le_trans ?_ hs₁
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← sq_abs (l : ℝ), ← Real.norm_eq_abs]
    nlinarith [norm_nonneg (l : ℝ)]
  have hK : bracket k ≤ A := by
    refine le_trans ?_ hs₂
    unfold bracket
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [norm_nonneg k]⟩
  have hS : 1 + ‖k‖ ^ 2 ≤ A ^ 2 :=
    (by nlinarith [norm_nonneg k] : 1 + ‖k‖ ^ 2 ≤ (1 + ‖k‖) ^ 2).trans
      (pow_le_pow_left₀ (by positivity) hs₂ _)
  have hSqrt := Real.sqrt_nonneg (1 + (l : ℝ) ^ 2)
  have hBracket : 0 ≤ bracket k := (QG.Geometry.bracket_pos k).le
  have hPow : auxModeWeight (s + 2) l k ≤ (A * A) ^ (s + 2) :=
    pow_le_pow_left₀ (mul_nonneg hSqrt hBracket) (mul_le_mul hL hK hBracket hA) _
  have hWeight : (1 + ‖k‖ ^ 2) * auxModeWeight (s + 2) l k ≤ A ^ N := by
    calc
      _ ≤ A ^ 2 * (A * A) ^ (s + 2) :=
        mul_le_mul hS hPow (auxModeWeight_nonneg _ _ _) (pow_nonneg hA _)
      _ = A ^ N := by
        rw [show N = 2 + 2 * (s + 2) by dsimp [N]; omega,
          pow_add A 2 (2 * (s + 2)), pow_mul A 2 (s + 2), pow_two A]
  have hSchwartz : (1 + ‖z‖) ^ N * ‖F z‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl F z)
  rw [norm_weightedMode, harmonic_window_formula hf hp h, norm_mul, Pi.smul_apply, smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg hC (spatialLoss_nonneg k)), spatialLoss, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc
    _ = d * (((1 + ‖k‖ ^ 2) * auxModeWeight (s + 2) l k) * ‖F z‖) := by
      change (auxModeWeight (s + 2) l k * (d * ‖F z‖)) * (1 + ‖k‖ ^ 2) = _
      ring
    _ ≤ d * (A ^ N * ‖F z‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)) (norm_nonneg _)
    _ = d * (1 + T) ^ N * ((1 + ‖z‖) ^ N * ‖F z‖) := by rw [show A ^ N = _ from mul_pow _ _ _]; ring
    _ ≤ C := mul_le_mul_of_nonneg_left hSchwartz (by unfold d; positivity)

open private modulationD_joint modulationD_periodic from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces

private theorem rapid_modulationD {f : Periodic} (hf : SmoothPeriodic f) (h : Rapid f)
    (Q : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (Function.uncurry (modulationD Q f i)) ∧ Rapid (modulationD Q f i) := by
  let v : ScalarModel.Four := (kr i 2 * Q, axis i)
  let L : (ScalarModel.Four →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have he : Function.uncurry (modulationD Q f i) = L ∘ fderiv ℝ (Function.uncurry f) :=
    modulationD_joint (hf.2.1 1) Q i
  have hD : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry f)) :=
    (contDiff_infty.mpr hf.2.1).fderiv_right (by simp)
  refine ⟨he ▸ L.contDiff.comp hD, fun m n => ?_⟩
  obtain ⟨C, hC⟩ := h m (n + 1)
  refine ⟨‖L‖ * C, fun t x => ?_⟩
  rw [he, L.iteratedFDeriv_comp_left hD.contDiffAt (by simp)]
  refine (mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) (by positivity)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC t x) (norm_nonneg _)

private theorem modeSourceNorm_zero_lt_top (s : ℕ) (p : ℝ≥0∞) :
    modeSourceNorm s p (0 : ModeDensity) < (∞ : ℝ≥0∞) := by
  have h (l : ℤ) : weightedMode s (0 : ModeDensity) l = 0 := by
    funext k
    simp [weightedMode]
  simp only [modeSourceNorm, h, eLpNorm_zero, tsum_zero, ENNReal.zero_lt_top]

/-- At a fixed design all moments required for smooth spatial translation
of the actual zero-source inputs are finite. The normalizations in the
metric and momentum slots are those used by the original contraction. -/
theorem carrierFree_sourceMoments (c : Constants) {u : CarrierData} (h : CarrierDecay u)
    (Q : ℝ) (s : ℕ) :
    (∀ i n, sourceMoment s 1 envelopeFrequency (carrierFreeValues c u i) n < (∞ : ℝ≥0∞)) ∧
    (∀ i n, sourceMoment s 1 envelopeFrequency (carrierFreeRates c Q u i) n < (∞ : ℝ≥0∞)) ∧
    (∀ i n, sourceMoment s 2 envelopeFrequency (carrierFreeRates c Q u i) n < (∞ : ℝ≥0∞)) := by
  have hq (i : Component) (m : ℕ) := rapid_periodic_harmonic_prices
    (contDiff_infty.mpr (u.regular i).1.2.1) (u.regular i).1.1 (h i).1 m
  have hp (i : Component) (m : ℕ) := rapid_periodic_harmonic_prices
    (contDiff_infty.mpr (u.regular i).2.2.1) (u.regular i).2.1 (h i).2 m
  have hD (i : Component) (j : Axis) (m : ℕ) :=
    let hd := rapid_modulationD (u.regular i).1 (h i).1 Q j
    rapid_periodic_harmonic_prices hd.1 (modulationD_periodic (u.regular i).1 Q j) hd.2 m
  have hV (m : ℕ) : ∀ i, modeSourceNorm m 1 (carrierFreeValues c u i) < (∞ : ℝ≥0∞) := by
    rintro (⟨i,j⟩ | i)
    · simp only [carrierFreeValues, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top (hq (tt i j) m).1
    · exact modeSourceNorm_zero_lt_top _ _
  have hW (m : ℕ) {p : ℝ≥0∞} (hP : p = 1 ∨ p = 2) :
      ∀ i, modeSourceNorm m p (carrierFreeRates c Q u i) < (∞ : ℝ≥0∞) := by
    have hPick {f : ModeDensity} (hh : modeSourceNorm m 1 f < (∞ : ℝ≥0∞) ∧
        modeSourceNorm m 2 f < (∞ : ℝ≥0∞)) : modeSourceNorm m p f < (∞ : ℝ≥0∞) := by
      rcases hP with rfl | rfl
      · exact hh.1
      · exact hh.2
    rintro (⟨k,i,j⟩ | ⟨i,j⟩ | i | i | i | ⟨i,j⟩)
    · simp only [carrierFreeRates, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top (hPick (hD (tt i j) k m))
    · simp only [carrierFreeRates, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top (hPick (hp (tt i j) m))
    · exact hPick (hp sc m)
    · exact hPick (hD sc i m)
    · exact modeSourceNorm_zero_lt_top _ _
    · exact modeSourceNorm_zero_lt_top _ _
  exact ⟨fun i => sourceMoment_envelope_lt_top_of_all_weights s 1
      (carrierFreeValues_measurable c u i) (fun n => hV (s + n) i),
    fun i => sourceMoment_envelope_lt_top_of_all_weights s 1
      (carrierFreeRates_measurable c Q u i) (fun n => hW (s + n) (Or.inl rfl) i),
    fun i => sourceMoment_envelope_lt_top_of_all_weights s 2
      (carrierFreeRates_measurable c Q u i) (fun n => hW (s + n) (Or.inr rfl) i)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
