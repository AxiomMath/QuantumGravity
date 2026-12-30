import QG.Scalar.Fields.Energy.Traces.RoundedPower
import QG.Scalar.Fields.Energy.Traces.FittedPrice

/-! The mass-normalized selector price controlled by the regular compression form. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

variable {H : Hilbert} {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
  {b : Guard.Cut x s J}

private theorem selectorPrice_measurable : Measurable (fun e : ℝ => e / selectorWeight e) := by
  apply measurable_id.div
  unfold selectorWeight
  exact measurable_const.add (Real.measurable_log.comp (Real.measurable_log.comp
    (measurable_const.add (measurable_const.max measurable_id))))

private theorem selectorWeight_pos (e : ℝ) : 0 < selectorWeight e :=
  (by norm_num : (0 : ℝ) < 3).trans_le (selectorWeight_lower e)

/-- The selector price in the unscaled rounded-energy law. -/
def roundedPriceMoment (A : Spectrum H) (v : H.E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (e / selectorWeight e) ∂A.law v

private theorem selectorPrice_comparison {a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d)
    (hda : d ≤ 2 * a) :
    d / selectorWeight d ≤ 2 * (a / selectorWeight a) ∧
      a / selectorWeight a ≤ 2 * (d / selectorWeight d) := by
  have hd := ha.trans had
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (2 * a) / selectorWeight d := div_le_div_of_nonneg_right hda (selectorWeight_pos _).le
      _ ≤ (2 * a) / selectorWeight a := div_le_div_of_nonneg_left (by positivity)
        (selectorWeight_pos _) (selectorWeight_mono had)
      _ = _ := mul_div_assoc ..
  · have hw := (selectorWeight_mono hda).trans (selectorWeight_double_le ha)
    calc
      _ ≤ d / selectorWeight a := div_le_div_of_nonneg_right had (selectorWeight_pos _).le
      _ = (2 * d) / (2 * selectorWeight a) := by
        field_simp [(selectorWeight_pos a).ne']
      _ ≤ (2 * d) / selectorWeight d := div_le_div_of_nonneg_left (by positivity)
        (selectorWeight_pos _) hw
      _ = _ := mul_div_assoc ..

private theorem shellEnergy_comparison {n : ℕ} (k : Shell n) :
    0 ≤ Guard.A c k ∧ Guard.A c k ≤ sumEnergy c k id ∧ sumEnergy c k id ≤ 2 * Guard.A c k := by
  have ha : 0 ≤ Guard.A c k := by
    change 0 ≤ ∑ i, rounded (frequency c (k i))
    exact Finset.sum_nonneg fun i _ => rounded_nonneg
      (mul_nonneg (Real.sqrt_nonneg (c.G * c.hbar)) (norm_nonneg (k i)))
  have h := (guardA_bounds c k).2.1
  refine ⟨ha, h, ?_⟩
  have hhalf : (1 / 2 : ℝ) ≤ (64 / 65 : ℝ) ^ 16 := by norm_num
  linarith only [(mul_le_mul_of_nonneg_right hhalf (ha.trans h)).trans (guardA_bounds c k).1]

/-- The free and rounded selector prices are comparable with factor two on
the common shell laws. The comparison also holds for infinite moments. -/
theorem rounded_free_price_comparison (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    let A := (roundedObservable c).spectral S
    fittedPriceMoment x v ≤ 2 * roundedPriceMoment A v ∧
      roundedPriceMoment A v ≤ 2 * fittedPriceMoment x v := by
  let A := roundedObservable c
  let F := ShellObservable.charge c.hbar
  let μ (i : WaveIndex) := weight (waveMeasure i) (S.coordinate i v)
  let price (e : ℝ) := ENNReal.ofReal (e / selectorWeight e)
  have hm : Measurable price := selectorPrice_measurable.ennreal_ofReal
  have hA :
      roundedPriceMoment (A.spectral S) v = ∑' i : WaveIndex, ∫⁻ k, price (Guard.A c k) ∂μ i := by
    change (∫⁻ e, price e ∂(A.spectral S).law v) = _
    rw [A.spectral_law, lintegral_sum_measure]
    exact tsum_congr fun i => lintegral_map hm (A.label_measurable i)
  have hD : fittedPriceMoment x v =
      ∑' i : WaveIndex, ∫⁻ k, price (sumEnergy c k id) ∂μ i := by
    unfold fittedPriceMoment
    rw [hF]
    change (∫⁻ e, price (e / c.mass) ∂((F.spectral S).law v).map Prod.fst) = _
    have hmD : Measurable (fun e : ℝ => price (e / c.mass)) :=
      hm.comp (measurable_id.div_const c.mass)
    rw [lintegral_map hmD measurable_fst, F.spectral_law, lintegral_sum_measure]
    apply tsum_congr
    intro i
    have hmeas : Measurable (fun p : Four => price (p.1 / c.mass)) :=
      hm.comp (measurable_fst.div_const c.mass)
    rw [lintegral_map hmeas (F.label_measurable i)]
    apply lintegral_congr
    intro k
    exact congrArg price (freeTotal_div_mass c k)
  change fittedPriceMoment x v ≤ 2 * roundedPriceMoment (A.spectral S) v ∧
      roundedPriceMoment (A.spectral S) v ≤ 2 * fittedPriceMoment x v
  rw [hA, hD]
  constructor
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    have hmA : Measurable (fun k : Shell i.1 => price (Guard.A c k)) :=
      hm.comp (measurable_guardA c i.1)
    rw [← lintegral_const_mul _ hmA]
    apply lintegral_mono
    intro k
    obtain ⟨ha, had, hda⟩ := shellEnergy_comparison (c := c) k
    simpa only [price, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal (selectorPrice_comparison ha had hda).1
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    have he : Measurable (fun k : Shell i.1 => sumEnergy c k id) := by
      unfold sumEnergy frequency
      fun_prop
    have hmD : Measurable (fun k : Shell i.1 => price (sumEnergy c k id)) := hm.comp he
    rw [← lintegral_const_mul _ hmD]
    apply lintegral_mono
    intro k
    obtain ⟨ha, had, hda⟩ := shellEnergy_comparison (c := c) k
    simpa only [price, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal (selectorPrice_comparison ha had hda).2

/-- The rounded selector price of the residual is bounded by its ordinary
first moment, represented by the extended square sum of the residual rows. -/
theorem roundedResidual_price_le (A : Spectrum H) (hA : A.nonnegative)
    (P T : Op H) (v : H.E) :
    roundedPriceMoment A (roundedResidual P T v) ≤
      ∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2) := by
  change roundedPriceMoment A (roundedResidual P T v) ≤
    ∑' j, ENNReal.ofReal (‖spectralRootRow A j (roundedResidual P T v)‖ ^ 2)
  rw [roundedPriceMoment, spectralRootRow_lintegral A hA (roundedResidual P T v)]
  apply lintegral_mono_ae
  filter_upwards [positiveAE hA (roundedResidual P T v)] with e he
  exact ENNReal.ofReal_le_ofReal (div_le_self he ((by norm_num : (1 : ℝ) ≤ 3).trans
    (selectorWeight_lower e)))

/-- The positive residual and fitted rows control the full normalized free
price on the initial block, without any finiteness assumptions on the rows. -/
theorem rounded_fitted_price_lintegral_bound (h : Canonical.BH.Windows b) (hw : b.w = selectorWeight)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (P T : Op x.H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ B : Set ℝ, MeasurableSet B → Commute P (((roundedObservable c).spectral S).P B))
    (hTevent : ∀ B : Set ℝ, MeasurableSet B → Commute T (((roundedObservable c).spectral S).P B)) :
    let A := (roundedObservable c).spectral S
    ∃ K : ℝ, 0 < K ∧ ∀ v : x.H.E,
      (∀ᵐ e ∂x.F.energy.law (T v), 2 * r s.floor ≤ e / c.mass) →
      fittedPriceMoment x (P v) ≤ ENNReal.ofReal K *
        ((∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2)) +
          ∑' j, ENNReal.ofReal (‖fittedColumn h j (T v)‖ ^ 2)) := by
  let A := (roundedObservable c).spectral S
  have hA := roundedSpectrum_nonnegative c S
  obtain ⟨κ, hκ, hfit⟩ := fittedColumn_price_integral_le_selector
  let K := max 2 (2 * 2 * κ⁻¹)
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro v hv
  let R := ∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2)
  let F := ∑' j, ENNReal.ofReal (‖fittedColumn h j (T v)‖ ^ 2)
  have hf : fittedPriceMoment x (T v) ≤ ENNReal.ofReal κ⁻¹ * F := by
    calc
      _ = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * fittedPriceMoment x (T v)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le), inv_mul_cancel₀ hκ.ne',
          ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfit b hw h (T v) hv) (by positivity)
  have hsum : roundedPriceMoment A (P v) =
      roundedPriceMoment A (roundedResidual P T v) + roundedPriceMoment A (T v) := by
    unfold roundedPriceMoment
    rw [roundedResidual_law_add A P T hP hPP hle hPevent hTevent v, lintegral_add_measure]
  change fittedPriceMoment x (P v) ≤ ENNReal.ofReal K * (R + F)
  calc
    _ ≤ 2 * roundedPriceMoment A (P v) := (rounded_free_price_comparison S hF (P v)).1
    _ ≤ 2 * (R + 2 * (ENNReal.ofReal κ⁻¹ * F)) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (roundedResidual_price_le A hA P T v)
          ((rounded_free_price_comparison S hF (T v)).2.trans
            (mul_le_mul_of_nonneg_left hf (by positivity)))) (by positivity)
    _ = ENNReal.ofReal 2 * R + ENNReal.ofReal (2 * 2 * κ⁻¹) * F := by
      rw [mul_add, ← mul_assoc 2 2, ← mul_assoc]
      norm_num [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * 2), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by positivity))
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by positivity))

/-- A finite extended selector-price budget gives integrability and a real moment bound. -/
theorem fittedPriceMoment_real_bound {v : x.H.E} {d : ℝ} (hd : 0 ≤ d)
    (h : fittedPriceMoment x v ≤ ENNReal.ofReal d) :
    Integrable (fun e : ℝ => (e / c.mass) / selectorWeight (e / c.mass)) (x.F.energy.law v) ∧
      (∫ e, (e / c.mass) / selectorWeight (e / c.mass) ∂x.F.energy.law v) ≤ d := by
  have hm : Measurable (fun e : ℝ => (e / c.mass) / selectorWeight (e / c.mass)) :=
    selectorPrice_measurable.comp (measurable_id.div_const c.mass)
  have hmass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hn : 0 ≤ᵐ[x.F.energy.law v] (fun e : ℝ => (e / c.mass) / selectorWeight (e / c.mass)) :=
    (positiveAE (freeOrbit x.F c.quantum).positive v).mono fun e he =>
      div_nonneg (div_nonneg he hmass.le) (selectorWeight_pos _).le
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hd).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  exact h

/-- Absorbing a negative budget of at most half the positive budget gives the
free selector-price lower comparison on the full realized form domain. -/
theorem rounded_fitted_price_form_lower (h : Canonical.BH.Windows b) (hw : b.w = selectorWeight)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (P T : Op x.H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ B : Set ℝ, MeasurableSet B → Commute P (((roundedObservable c).spectral S).P B))
    (hTevent : ∀ B : Set ℝ, MeasurableSet B → Commute T (((roundedObservable c).spectral S).P B))
    (C : Spectrum x.H)
    (hhigh : ∀ v ∈ C.root.domain, ∀ᵐ e ∂x.F.energy.law (T v), 2 * r s.floor ≤ e / c.mass)
    (hbudget : ∀ v ∈ C.root.domain,
      let A := (roundedObservable c).spectral S
      ∃ p n : ℝ, 0 ≤ p ∧ n ≤ p / 2 ∧ rawMean C v = p - n ∧
        (∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2)) +
          (∑' j, ENNReal.ofReal (‖fittedColumn h j (T v)‖ ^ 2)) ≤ ENNReal.ofReal p) :
    ∃ K : ℝ, 0 < K ∧ ∀ v ∈ C.root.domain,
      Integrable (fun e : ℝ => (e / c.mass) / selectorWeight (e / c.mass)) (x.F.energy.law (P v)) ∧
      (∫ e, (e / c.mass) / selectorWeight (e / c.mass) ∂x.F.energy.law (P v)) ≤ K * rawMean C v := by
  obtain ⟨K, hK, he⟩ :=
    rounded_fitted_price_lintegral_bound h hw S hF P T hP hPP hle hPevent hTevent
  refine ⟨2 * K, by positivity, ?_⟩
  intro v hv
  obtain ⟨p, n, hp, hn, hc, hsum⟩ := hbudget v hv
  have hprice := (he v (hhigh v hv)).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [← ENNReal.ofReal_mul hK.le] at hprice
  obtain ⟨hi, hb⟩ := fittedPriceMoment_real_bound (mul_nonneg hK.le hp) hprice
  refine ⟨hi, hb.trans ?_⟩
  have hp' : p ≤ 2 * rawMean C v := by linarith only [hc, hn]
  calc
    K * p ≤ K * (2 * rawMean C v) := mul_le_mul_of_nonneg_left hp' hK.le
    _ = _ := by ring

end QG.Scalar.Fields
