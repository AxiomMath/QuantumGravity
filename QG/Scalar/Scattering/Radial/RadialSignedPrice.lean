import QG.Scalar.Scattering.Radial.RadialMovingFourier
import QG.Scalar.Scattering.Radial.RadialMultiplierDecay
import QG.Scalar.Scattering.Radial.RadialScalarWaves

/-! Uniform quantitative signed PV comparison on smooth timelike radial bands. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private radialFreeL2_error_sq radialMultiplier_neg fourier_freeRadial_conj
  from QG.Scalar.Scattering.Radial.RadialFreeLimit

private theorem freeRadialSchwartz_norm_fourier (ϑ : Cutoff) (v : Space3) {a b : ℝ}
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ) :
    (∫ ξ, ‖(𝓕 (freeRadialSchwartz ϑ v t hf hfs) : 𝓢(ℝ, ℂ)) ξ‖ ^ 2) = ∫ y, ‖f y‖ ^ 2 := by
  rw [SchwartzMap.integral_norm_sq_fourier]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ‖freeRadialColumn ϑ v f t y‖ ^ 2 = _
  rw [freeRadialColumn, norm_mul, show ‖cis (-(t * (momentumAt ϑ v y).1))‖ = 1 from
    Complex.norm_exp_I_mul_ofReal _, one_mul]

private theorem radialPV_positive_price (ϑ : Cutoff) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hmult : ∀ w ξ : ℝ, 0 < w → ξ < 0 → ‖radialMultiplier ϑ w ξ - Complex.I‖ ≤ C / (w*(-ξ))^(n+1))
    (v : Space3) {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {m F₀ F₁ M : ℝ}
    (hm : 0 < m) (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁) (hM : 0 ≤ M)
    (hband : ∀ y ∈ Icc a b,
      m ≤ deriv (fun z => (momentumAt ϑ v z).1) y ∧ ‖f y‖ ≤ F₀ ∧ ‖deriv f y‖ ≤ F₁ ∧
      |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ M)
    {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
    ‖radialFourierOperator ϑ w g - Complex.I • g‖^2 ≤
      (C/(w*(t*m/(4*Real.pi)))^(n+1))^2 * (∫ y, ‖f y‖^2) +
      (radialMultiplierBound ϑ + 1)^2 * (((b-a)*(F₁+F₀*M/(m/2)))^2 / (t*m/2)) := by
  let g := freeRadialSchwartz ϑ v t hf hfs
  let F : 𝓢(ℝ, ℂ) := 𝓕 g
  let R := -(t*m)/(4*Real.pi)
  let L := C/(w*(t*m/(4*Real.pi)))^(n+1)
  let K := radialMultiplierBound ϑ + 1
  let e := fun ξ => ‖radialMultiplier ϑ w ξ - Complex.I‖ ^ 2 * ‖F ξ‖ ^ 2
  have hR : 0 < -R := by
    dsimp [R]
    rw [neg_div, neg_neg]
    positivity [Real.pi_pos]
  have hFi : Integrable (fun ξ => ‖F ξ‖ ^ 2) := (F.memLp 2 volume).integrable_norm_pow (by norm_num)
  have hK (ξ : ℝ) : ‖radialMultiplier ϑ w ξ - Complex.I‖ ≤ K :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_I]; exact add_le_add (norm_radialMultiplier_le ϑ w ξ) le_rfl)
  have hei : Integrable e := by
    refine (hFi.const_mul (K^2)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((((continuous_radialMultiplier ϑ w).sub continuous_const).norm.pow 2).mul
        (F.continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hK ξ) 2) (sq_nonneg _)
  have hlow : (∫ ξ in Iic R, e ξ) ≤ L^2 * (∫ y, ‖f y‖^2) := by
    have hb := setIntegral_mono_on hei.integrableOn (hFi.const_mul (L^2)).integrableOn
      (measurableSet_Iic (a := R)) (fun ξ hξ => ?_)
    · rw [integral_const_mul] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [← freeRadialSchwartz_norm_fourier ϑ v hf hfs t]
      exact setIntegral_le_integral hFi (Eventually.of_forall fun _ => sq_nonneg _)
    · have hξ' : ξ ≤ R := hξ
      have hneg : ξ < 0 := hξ'.trans_lt (neg_pos.mp hR)
      have hwR : 0 < w * (-R) := mul_pos hw hR
      have hwide : w * (-R) ≤ w * (-ξ) := mul_le_mul_of_nonneg_left (neg_le_neg hξ') hw.le
      have hMξ := (hmult _ _ hw hneg).trans
        (div_le_div_of_nonneg_left hC (pow_pos hwR _) (pow_le_pow_left₀ hwR.le hwide _))
      have hL : C / (w * -R)^(n+1) = L := by dsimp [L, R]; rw [neg_div, neg_neg]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL ▸ hMξ) 2) (sq_nonneg _)
  have hhigh : (∫ ξ in Ioi R, e ξ) ≤ K^2 * (((b-a)*(F₁+F₀*M/(m/2)))^2 / (t*m/2)) := by
    have hb := setIntegral_mono_on hei.integrableOn (hFi.const_mul (K^2)).integrableOn
      (measurableSet_Ioi (a := R)) (fun ξ _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hK ξ) 2) (sq_nonneg ‖F ξ‖))
    rw [integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (freeRadialColumn_fourier_moving_tail ϑ v hab hf hfs hm hF₀ hF₁ hM hband ht) (sq_nonneg _))
  change ‖radialFourierOperator ϑ w (g.toLp 2 volume) - Complex.I • g.toLp 2 volume‖^2 ≤ _
  rw [radialFreeL2_error_sq]
  change (∫ ξ, e ξ) ≤ _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := R),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hei.integrableOn hei.integrableOn]
  exact add_le_add hlow hhigh

/-- Uniform signed PV error on the actual Fourier multiplier, expressed in
terms of the mass and energy floors of the moving timelike band. The sign
is positive for future free conjugation and negative for past conjugation. -/
theorem radialPV_signed_moving_band_price (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Space3) {a b : ℝ} (_hab : a < b) {f : ℝ → ℂ}
      (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0)
      {m₀ E₁ F₀ F₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁) (_hF₀ : 0 ≤ F₀) (_hF₁ : 0 ≤ F₁),
      (∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E₁ ∧ ‖f y‖ ≤ F₀ ∧ ‖deriv f y‖ ≤ F₁) →
      ∀ w > (0 : ℝ), ∀ t ≠ (0 : ℝ),
      let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
      let m := m₀^2/E₁
      let sign := if 0 < t then Complex.I else -Complex.I
      ‖radialFourierOperator ϑ w g - sign • g‖ ^ 2 ≤
        (C/(w*(|t| * m/(4*Real.pi)))^(n+1))^2 * (∫ y, ‖f y‖ ^ 2) +
        (radialMultiplierBound ϑ + 1)^2 * (((b-a)*(F₁+F₀*(2*E₁)/(m/2)))^2 / (|t| * m/2)) := by
  obtain ⟨C, hC, hM⟩ := radialMultiplier_signed_decay ϑ n
  refine ⟨C, hC, ?_⟩
  intro v a b hab f hf hfs m₀ E₁ F₀ F₁ hm₀ hE₁ hF₀ hF₁ hband w hw t ht
  let m := m₀^2/E₁
  have hm : 0 < m := by positivity
  have h' y hy := momentumAt_energy_derivatives_on_band ϑ v hm₀ (hband y hy).1 (hband y hy).2.1
  have hM' (w ξ : ℝ) (hw : 0 < w) (hξ : ξ < 0) := (hM w ξ hw).2 hξ
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hfn : ContDiff ℝ ∞ (fun y => conj (f y)) := Complex.conjCLE.contDiff.comp hf
    have hfsn : ∀ y ∉ Ioo a b, conj (f y) = 0 := fun y hy => by rw [hfs y hy, map_zero]
    have hs : ∀ y, ‖deriv (fun x => conj (f x)) y‖ = ‖deriv f y‖ := by
      intro y
      have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
        ((hf.differentiable (by simp) y).hasDerivAt)).deriv
      change deriv (fun x => conj (f x)) y = conj (deriv f y) at hd
      rw [hd, Complex.norm_conj]
    have hp := radialPV_positive_price ϑ n hC hM' v hab hfn hfsn hm hF₀ hF₁ (by positivity)
      (fun y hy => ⟨(h' y hy).1, by simpa only [Complex.norm_conj] using (hband y hy).2.2.1,
        hs y ▸ (hband y hy).2.2.2, (h' y hy).2⟩) hw (neg_pos.mpr hneg)
    let F := freeRadialSchwartz ϑ v t hf hfs
    let G := freeRadialSchwartz ϑ v (-t) hfn hfsn
    have he : ‖radialFourierOperator ϑ w (G.toLp 2 volume) - Complex.I • G.toLp 2 volume‖ ^ 2 =
        ‖radialFourierOperator ϑ w (F.toLp 2 volume) - (-Complex.I) • F.toLp 2 volume‖ ^ 2 := by
      rw [radialFreeL2_error_sq, radialFreeL2_error_sq]
      rw [← integral_neg_eq_self (μ := (volume : Measure ℝ))]
      apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      rw [radialMultiplier_neg]
      have hs : -radialMultiplier ϑ w ξ - Complex.I = -(radialMultiplier ϑ w ξ - -Complex.I) := by ring
      rw [hs, norm_neg]
      congr 2
      change ‖𝓕 (freeRadialColumn ϑ v (fun y => conj (f y)) (-t)) (-ξ)‖ =
          ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖
      rw [fourier_freeRadial_conj ϑ v f t ξ, Complex.norm_conj]
    change ‖radialFourierOperator ϑ w (F.toLp 2 volume) -
      (if 0 < t then Complex.I else -Complex.I) • F.toLp 2 volume‖ ^ 2 ≤ _
    rw [ite_eq_right hneg.not_gt, ← he, abs_of_neg hneg]
    simpa only [Complex.norm_conj] using hp
  · simp only [ite_eq_left hpos, abs_of_pos hpos]
    exact radialPV_positive_price ϑ n hC hM' v hab hf hfs hm hF₀ hF₁ (by positivity)
      (fun y hy => ⟨(h' y hy).1, (hband y hy).2.2.1, (hband y hy).2.2.2, (h' y hy).2⟩) hw hpos

end QG.Scalar.Scattering
