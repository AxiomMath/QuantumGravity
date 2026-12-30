import QG.Boson.Characteristics.Plancherel

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal FourierTransform Topology

namespace QG.Boson.Characteristics
open ScalarModel Recognition

variable {H : Hilbert} (U : ℝ → Unitary H H) (hc : ∀ v, Continuous fun t => U t v)

private def windowFun (a : ℝ) (v : H.E) : ℝ → H.E :=
  (Set.Icc (0 : ℝ) a).indicator (fun s => U s v)

include hc in
private theorem windowMem (a : ℝ) (v : H.E) : MemLp (windowFun U a v) 2 volume := by
  rw [windowFun, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 a)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  apply MemLp.of_bound (hc v).aestronglyMeasurable ‖v‖
  exact ae_of_all _ fun s => ((U s).norm_map v).le

private def window (a : ℝ) (v : H.E) : TimeL2 H :=
  (windowMem U hc a v).toLp _

private theorem coe_window (a : ℝ) (v : H.E) :
    window U hc a v =ᵐ[volume] windowFun U a v :=
  (windowMem U hc a v).coeFn_toLp

variable (hgroup : ∀ s t v, U s (U t v) = U (s + t) v)

include hgroup

private theorem group_zero (v : H.E) : U 0 v = v := by
  apply (U 0).injective
  rw [hgroup, zero_add]

include hc

private theorem window_inner (a t : ℝ) (v : H.E) :
    ⟪window U hc a v, shift t (window U hc a v)⟫_ℂ =
      max 0 (a - |t|) • ⟪v, U t v⟫_ℂ := by
  let I := Set.Icc (max 0 (-t)) (min a (a - t))
  have hI (s : ℝ) : s ∈ I ↔ s ∈ Set.Icc 0 a ∧ s + t ∈ Set.Icc 0 a := by
    simp only [I, Set.mem_Icc, max_le_iff, le_min_iff]
    constructor <;> intro h <;> obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := h <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  calc
    _ = ∫ s, I.indicator (fun _ => ⟪v, U t v⟫_ℂ) s := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_window U hc a v, coe_shift t (window U hc a v),
        (shiftPreserving t).quasiMeasurePreserving.ae_eq_comp (coe_window U hc a v)]
        with s h₁ h₂ h₃
      rw [h₁, h₂, show window U hc a v (s + t) = windowFun U a v (s + t) from h₃]
      by_cases hs : s ∈ Set.Icc 0 a
      · by_cases ht : s + t ∈ Set.Icc 0 a
        · simp only [windowFun, Set.indicator_of_mem hs, Set.indicator_of_mem ht,
            Set.indicator_of_mem ((hI s).mpr ⟨hs, ht⟩)]
          rw [← hgroup, (U s).inner_map_map]
        · simp [windowFun, hI, ht]
      · simp [windowFun, hI, hs]
    _ = _ := by
      have hlength : min a (a - t) - max 0 (-t) = a - |t| := by
        rcases le_total 0 t with ht | ht
        · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg ht, sub_zero]
        · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos ht]
      rw [integral_indicator_const _ (by exact measurableSet_Icc), measureReal_def,
        show volume I = ENNReal.ofReal (a - |t|) by dsimp [I]; rw [Real.volume_Icc, hlength],
        ENNReal.toReal_ofReal', max_comm]

private theorem integral_fourier_sq (a : ℝ) (ha : 0 ≤ a) (v : H.E) (hv : ‖v‖ = 1) :
    ∫ ξ, ‖𝓕 (window U hc a v) ξ‖ ^ 2 = a := by
  let f := window U hc a v
  have hself : ⟪f, f⟫_ℂ = (a : ℂ) := by
    have hzero : shift 0 f = f := by
      apply Lp.ext
      simpa using coe_shift 0 f
    have hvv : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
    have h := window_inner U hc hgroup a 0 v
    change ⟪f, shift 0 f⟫_ℂ = _ at h
    rwa [hzero, abs_zero, sub_zero, max_eq_right ha, group_zero U hgroup,
      hvv, Complex.real_smul, mul_one] at h
  have h := (Lp.inner_fourier_eq f f).trans hself
  rw [L2.inner_def] at h
  have hξ (ξ : ℝ) : ⟪𝓕 f ξ, 𝓕 f ξ⟫_ℂ = ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  simp_rw [hξ, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

omit hgroup hc

private def density (f : TimeL2 H) (a : ℝ) (ξ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2 / a)

/-- The normalized power spectrum of the orbit restricted to the time window ([0,a]). -/
def windowLaw (a : ℝ) (v : H.E) : Measure ℝ :=
  (volume.withDensity (density (window U hc a v) a)).map (fun ξ => 2 * Real.pi * ξ)

private theorem density_meas (f : TimeL2 H) (a : ℝ) :
    AEMeasurable (density f a) volume := by
  unfold density
  exact ((Lp.aestronglyMeasurable (𝓕 f)).norm.aemeasurable.pow_const 2 |>.div_const a).ennreal_ofReal

include hgroup hc

theorem windowLaw_probability (a : ℝ) (ha : 0 < a) (v : H.E) (hv : ‖v‖ = 1) :
    IsProbabilityMeasure (windowLaw U hc a v) := by
  let f := window U hc a v
  have hi : Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2 / a) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 f))).mp
      (Lp.memLp (𝓕 f))).div_const a
  have hn : 0 ≤ᵐ[volume] fun ξ => ‖𝓕 f ξ‖ ^ 2 / a :=
    ae_of_all _ fun ξ => div_nonneg (sq_nonneg _) ha.le
  constructor
  rw [windowLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ ξ, ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2 / a)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div,
    integral_fourier_sq U hc hgroup a ha.le v hv, div_self ha.ne', ENNReal.ofReal_one]

theorem windowLaw_charFun (a : ℝ) (ha : 0 < a) (v : H.E) (t : ℝ) :
    charFun (windowLaw U hc a v) t = (max 0 (a - |t|) / a) • ⟪v, U t v⟫_ℂ := by
  let f := window U hc a v
  have hmul : AEStronglyMeasurable (wave t) (windowLaw U hc a v) :=
    (waveBB t).1.aestronglyMeasurable
  rw [← waveChar]
  change (∫ x, wave t x ∂(volume.withDensity (density f a)).map
    (fun ξ => 2 * Real.pi * ξ)) = _
  rw [integral_map (by fun_prop) hmul,
    integral_withDensity_eq_integral_toReal_smul₀ (density_meas f a)
      (ae_of_all _ fun ξ => ENNReal.ofReal_lt_top)]
  have h : ⟪f, shift t f⟫_ℂ = ∫ ξ, phase t ξ * (‖𝓕 f ξ‖ ^ 2 : ℝ) := by
    rw [← Lp.inner_fourier_eq, fourier_shift, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coe_modulate t (𝓕 f)] with ξ hξ
    rw [hξ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  calc
    _ = (a⁻¹ : ℂ) * (∫ ξ, phase t ξ * (‖𝓕 f ξ‖ ^ 2 : ℝ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      change (density f a ξ).toReal • phase t ξ = (a⁻¹ : ℂ) * (phase t ξ * _)
      rw [show (density f a ξ).toReal = ‖𝓕 f ξ‖ ^ 2 / a from
        ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) ha.le)]
      simp only [Complex.real_smul, Complex.ofReal_div]
      ring
    _ = _ := by
      rw [← h, show ⟪f, shift t f⟫_ℂ = _ from window_inner U hc hgroup a t v]
      simp only [Complex.real_smul, Complex.ofReal_div]
      ring

end QG.Boson.Characteristics
