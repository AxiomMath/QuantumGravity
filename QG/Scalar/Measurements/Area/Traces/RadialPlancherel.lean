import QG.Scalar.Measurements.Area.Traces.RadialEnergy

/-! Plancherel for the zero-extended outgoing profile, allowing the derivative
to have a jump at the vertex. -/

noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped ContDiff ComplexConjugate Interval Topology FourierTransform

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

open private wave wave_integrable transform1_integrable_eq from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
open private expPhase_deriv real_fourier_conj line_fourier_ae_eq_L2 line_fourier_integral_norm_sq
  LineL2 from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem deriv_zero_on_open {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ t ∈ s, f t = 0) {t : ℝ} (ht : t ∈ s) : deriv f t = 0 := by
  have hs' : ∀ᶠ r in 𝓝 t, r ∈ s := hs.mem_nhds ht
  have h : f =ᶠ[𝓝 t] (0 : ℝ → ℝ) := hs'.mono hf
  rw [h.deriv_eq, Pi.zero_def, deriv_const]

private theorem deriv_zero_off_band {f : ℝ → ℝ} {b : ℝ}
    (hf₀ : ∀ t ≤ 0, f t = 0) (hfB : ∀ t ≥ b, f t = 0)
    {t : ℝ} (ht : t ∉ Icc 0 b) : deriv f t = 0 := by
  by_cases ht₀ : t < 0
  · exact deriv_zero_on_open isOpen_Iio (fun r hr => hf₀ r (show r < 0 from hr).le) ht₀
  · exact deriv_zero_on_open isOpen_Ioi (fun r hr => hfB r (show b < r from hr).le)
      (lt_of_not_ge fun htB => ht ⟨le_of_not_gt ht₀, htB⟩)

private theorem ray_energy_deriv_data {f : ℝ → ℝ} {b : ℝ}
    (hf₀ : ∀ t ≤ 0, f t = 0) (hfB : ∀ t ≥ b, f t = 0)
    (hd : IntegrableOn (fun t => (deriv f t)^2) (Ioi 0)) :
    Integrable (deriv f) ∧ MemLp (deriv f) 2 volume ∧
      (∫ t, (deriv f t)^2) = ∫ t in Ioi (0 : ℝ), (deriv f t)^2 := by
  have hm := (measurable_deriv f).aestronglyMeasurable (μ := volume)
  have hae : (Ioi 0).indicator (fun t => (deriv f t)^2) =ᵐ[volume] fun t => (deriv f t)^2 := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      simpa only [ae_iff, not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
    filter_upwards [hne] with t ht
    by_cases h : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from h)]
    · have ht₀ := lt_of_le_of_ne (le_of_not_gt h) ht
      rw [indicator_of_notMem (show t ∉ Ioi 0 from h),
        deriv_zero_on_open isOpen_Iio (fun r hr => hf₀ r (show r < 0 from hr).le) ht₀, zero_pow (by decide : 2 ≠ 0)]
  have hM : MemLp (deriv f) 2 volume :=
    (memLp_two_iff_integrable_sq hm).2 ((hd.integrable_indicator measurableSet_Ioi).congr hae)
  have hF : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let _ : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) b)) := hF
  have hIcc : IntegrableOn (deriv f) (Icc 0 b) := (hM.restrict (Icc 0 b)).integrable (by norm_num)
  have hI := hIcc.integrable_indicator measurableSet_Icc
  refine ⟨hI.congr (ae_of_all _ fun t => ?_), hM, ?_⟩
  · by_cases ht : t ∈ Icc 0 b
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, deriv_zero_off_band hf₀ hfB ht]
  · rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae hae.symm

private theorem compact_fourier_deriv {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : Continuous f) (hf : DifferentiableOn ℝ f (Ioi 0)) (hi : Integrable f)
    (hf₀ : ∀ t ≤ 0, f t = 0) (hfB : ∀ t ≥ b, f t = 0) (hd : Integrable (deriv f))
    (ξ : ℝ) :
    transform1 (deriv f) ξ = (ξ : ℂ)*Complex.I*transform1 f ξ := by
  let P (x : ℝ) := wave ξ x
  let F (x : ℝ) : ℂ := f x
  let D (x : ℝ) : ℂ := Complex.ofReal (deriv f x)
  let m : ℂ := (ξ : ℂ)*Complex.I
  have hcP : Continuous P := by unfold P wave cis; fun_prop
  have hcF : Continuous F := Complex.continuous_ofReal.comp hc
  have hD : Integrable D := Complex.ofRealCLM.integrable_comp hd
  have hPf (x : ℝ) : HasDerivAt P (-m*P x) x := by
    simpa only [P, m, wave, cis, neg_mul] using expPhase_deriv ξ x
  have hF x (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt F (D x) x :=
    ((hf.differentiableAt (Ioi_mem_nhds hx.1)).hasDerivAt).ofReal_comp
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := b) hcP.continuousOn hcF.continuousOn (fun x _ => hPf x)
    (fun x hx => hF x (by rwa [min_eq_left hb.le, max_eq_right hb.le] at hx))
    ((continuous_const.mul hcP).intervalIntegrable 0 b) (hD.intervalIntegrable)
  have hEnd : P b * F b - P 0 * F 0 = 0 := by simp [F, hf₀ 0 le_rfl, hfB b le_rfl]
  have hIF : (∫ x in (0 : ℝ)..b, P x * F x) = ∫ x, P x * F x := by
    rw [intervalIntegral.integral_of_le hb.le]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      by_cases h : 0 < x
      · simp [F, hfB x (le_of_not_ge fun hxB => hx ⟨h, hxB⟩)]
      · simp [F, hf₀ x (le_of_not_gt h)]
  have hID : (∫ x in (0 : ℝ)..b, P x * D x) = ∫ x, P x * D x := by
    rw [intervalIntegral.integral_of_le hb.le, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [D, deriv_zero_off_band hf₀ hfB hx]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, hID, hIF, hEnd] at hIBP
  have he : (∫ x, P x * D x) = m * ∫ x, P x * F x := by linear_combination hIBP
  rw [transform1_integrable_eq hd, transform1_integrable_eq hi]
  change (∫ x, P x * D x) / _ = m*((∫ x, P x * F x)/_)
  rw [he, mul_div_assoc]

/-- Exact positive-frequency energy including the vertex behavior of a
zero-extended outgoing profile. -/
theorem compact_positive_frequency_energy {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : Continuous f) (hf : DifferentiableOn ℝ f (Ioi 0)) (hi : Integrable f)
    (hf₀ : ∀ t ≤ 0, f t = 0) (hfB : ∀ t ≥ b, f t = 0)
    (hd : IntegrableOn (fun t => (deriv f t)^2) (Ioi 0)) :
    let W : ℝ → ℝ := fun ξ => ξ^2 * ‖transform1 f ξ‖^2
    Integrable W ∧ (∫ ξ in Ioi (0 : ℝ), W ξ) = (∫ t in Ioi (0 : ℝ), (deriv f t)^2)/2 := by
  intro W
  obtain ⟨hd₁, hd₂, hDerg⟩ := ray_energy_deriv_data hf₀ hfB hd
  let d (x : ℝ) : ℂ := Complex.ofReal (deriv f x)
  have hd₁' : Integrable d := Complex.ofRealCLM.integrable_comp hd₁
  have hd₂' : MemLp d 2 volume := Complex.ofRealCLM.comp_memLp' hd₂
  let D := hd₂'.toLp d
  let q := 2*Real.pi
  have hq : 0 < q := by dsimp [q]; positivity
  have hFour (k : ℝ) : (𝓕 d) k = (Real.sqrt q : ℂ)*transform1 (deriv f) (q*k) := by
    rw [transform1_integrable_eq hd₁, mul_div_cancel₀ _ (by
      exact_mod_cast (Real.sqrt_pos.mpr hq).ne' : (Real.sqrt q : ℂ) ≠ 0)]
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr with x
    have he : -2 * Real.pi * x * k = -(q*k)*x := by dsimp [q]; ring
    change Complex.exp (Complex.ofReal (-2 * Real.pi * x * k) * Complex.I) * d x =
      wave (q*k) x * d x
    rw [he, wave, cis, mul_comm Complex.I]
  have hEq : (fun k => W (q*k)) =ᵐ[volume] fun k => q⁻¹ * ‖(𝓕 D : LineL2) k‖^2 := by
    filter_upwards [line_fourier_ae_eq_L2 hd₁' hd₂'] with k hk
    rw [← hk, hFour, compact_fourier_deriv hb hc hf hi hf₀ hfB hd₁]
    simp only [W, norm_mul, Complex.norm_I, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq.le]
    field_simp [hq.ne']
  have hWq : Integrable (fun k => W (q*k)) :=
    ((Lp.memLp (𝓕 D : LineL2)).norm.integrable_sq.const_mul q⁻¹).congr hEq.symm
  have hW : Integrable W := (integrable_comp_mul_left_iff W hq.ne').1 hWq
  have hWhole : (∫ ξ, W ξ) = ∫ t in Ioi (0 : ℝ), (deriv f t)^2 := by
    have he : (∫ k, W (q*k)) = q⁻¹ * ∫ t, ‖D t‖^2 := by
      rw [integral_congr_ae hEq, integral_const_mul, line_fourier_integral_norm_sq]
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hq), smul_eq_mul] at he
    rw [mul_left_cancel₀ (inv_ne_zero hq.ne') he, ← hDerg]
    apply integral_congr_ae
    filter_upwards [hd₂'.coeFn_toLp] with t ht
    change D t = d t at ht
    rw [ht]
    dsimp only [d]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hEven (ξ : ℝ) : W (-ξ) = W ξ := by
    have hC : transform1 f (-ξ) = conj (transform1 f ξ) := by
      simp_rw [transform1_integrable_eq hi, div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal]
      congr 1
      change _ = Complex.conjCLE.toContinuousLinearMap (∫ x, wave ξ x * (f x : ℂ))
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (wave_integrable hi ξ)]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change wave (-ξ) t * (f t : ℂ) = conj (wave ξ t * (f t : ℂ))
        simp only [wave, cis, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.conj_I, neg_mul, neg_neg, Complex.ofReal_neg]
        ring_nf
        rw [map_neg, Complex.conj_ofReal]
        ring
    dsimp only [W]
    rw [neg_sq, hC, Complex.norm_conj]
  have hNeg : (∫ ξ in Iio (0 : ℝ), W ξ) = ∫ ξ in Ioi (0 : ℝ), W ξ := by
    rw [← integral_Iic_eq_integral_Iio, ← show -(0 : ℝ) = 0 by simp, ← integral_comp_neg_Ioi,
      neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ => hEven ξ
  have hu : Ioi (0 : ℝ) ∪ Iio 0 = ({0} : Set ℝ)ᶜ := by
    ext ξ
    simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  have hDis : Disjoint (Ioi (0 : ℝ)) (Iio 0) := disjoint_left.mpr fun _ hp hn =>
    lt_asymm (mem_Ioi.mp hp) (mem_Iio.mp hn)
  have hFold : (∫ ξ, W ξ) = 2 * ∫ ξ in Ioi (0 : ℝ), W ξ := by
    rw [← show (∫ ξ in Ioi (0 : ℝ) ∪ Iio 0, W ξ) = ∫ ξ, W ξ by
        rw [hu, restrict_compl_singleton], setIntegral_union hDis measurableSet_Iio hW.integrableOn
        hW.integrableOn, hNeg]
    ring
  exact ⟨hW, by linarith⟩

end QG.Scalar.Measurements.Area.Cone
