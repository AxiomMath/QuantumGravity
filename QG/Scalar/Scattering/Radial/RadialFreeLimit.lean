import QG.Scalar.Scattering.Radial.RadialNonstationary
import QG.Scalar.Scattering.Radial.RadialFourierCore

/-! The future strong radial limit on a compactly supported smooth scalar
half-density, in the exact free total-energy dispersion. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap InnerProductSpace ContDiff ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private abbrev RadialL2 := Lp ℂ 2 (volume : Measure ℝ)

private theorem smooth_freeRadialColumn (ϑ : Cutoff) (v : Space3) (t : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (freeRadialColumn ϑ v f t) := by
  have hm : ContDiff ℝ ∞ (massAt ϑ) := by unfold massAt; fun_prop
  have hE : ContDiff ℝ ∞ (fun y => (momentumAt ϑ v y).1) := by
    change ContDiff ℝ ∞ (fun y => Real.sqrt (‖v‖ ^ 2 + massAt ϑ y ^ 2))
    exact (contDiff_const.add (hm.pow 2)).sqrt (fun y =>
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_pos (massAt_pos ϑ y))).ne')
  unfold freeRadialColumn cis
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hE).neg))).cexp.mul hf

private theorem compact_freeRadialColumn (ϑ : Cutoff) (v : Space3) (t : ℝ) {a b : ℝ}
    {f : ℝ → ℂ} (hfs : ∀ y ∉ Ioo a b, f y = 0) :
    HasCompactSupport (freeRadialColumn ϑ v f t) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc
  intro y hy
  by_contra hn
  exact hy (by simp [freeRadialColumn, hfs y (fun h => hn (Ioo_subset_Icc_self h))])

def freeRadialSchwartz (ϑ : Cutoff) (v : Space3) (t : ℝ) {a b : ℝ}
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0) : 𝓢(ℝ, ℂ) :=
  (compact_freeRadialColumn ϑ v t hfs).toSchwartzMap (smooth_freeRadialColumn ϑ v t hf)

private theorem norm_sq_radialL2 (f : RadialL2) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

private theorem radialMultiplier_small_atBot_uniform (ϑ : Cutoff) {lo δ : ℝ}
    (hlo : 0 < lo) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ ξ ≤ R, ∀ w ≥ lo, ‖radialMultiplier ϑ w ξ - Complex.I‖ < δ := by
  have he : ∀ᶠ ξ : ℝ in atBot, ‖radialMultiplier ϑ 1 ξ - Complex.I‖ < δ := by
    have h := (tendsto_radialMultiplier_atBot ϑ zero_lt_one).eventually
      (Metric.ball_mem_nhds _ hδ)
    simpa only [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨A, hA⟩ := eventually_atBot.mp he
  let R := min (A / lo) 0
  refine ⟨R, fun ξ hξ w hw => ?_⟩
  have hξ₀ : ξ ≤ 0 := hξ.trans (min_le_right _ _)
  have hξA : ξ ≤ A / lo := hξ.trans (min_le_left _ _)
  have hprod : w * ξ ≤ A := calc
    w * ξ ≤ lo * ξ := mul_le_mul_of_nonpos_right hw hξ₀
    _ ≤ A := by simpa only [mul_comm lo ξ] using (le_div_iff₀ hlo).mp hξA
  have hscale : radialMultiplier ϑ w ξ = radialMultiplier ϑ 1 (w * ξ) := by
    simp only [radialMultiplier, one_mul]
  rw [hscale]
  exact hA _ hprod

private theorem radialFreeL2_error_sq (ϑ : Cutoff) (w : ℝ) (z : ℂ) (g : 𝓢(ℝ, ℂ)) :
    ‖radialFourierOperator ϑ w (g.toLp 2 volume) - z • g.toLp 2 volume‖ ^ 2 =
      ∫ ξ, ‖radialMultiplier ϑ w ξ - z‖ ^ 2 * ‖(𝓕 g) ξ‖ ^ 2 := by
  let T := radialFourierOperator ϑ w (g.toLp 2 volume)
  let F := (𝓕 g : 𝓢(ℝ, ℂ)).toLp 2 volume
  let H := (𝓕 (T - z • g.toLp 2 volume) : RadialL2)
  have hH : H = (𝓕 T : RadialL2) - z • F := by
    change fourierCLM ℂ RadialL2 (T - z • g.toLp 2 volume) = _
    rw [map_sub, map_smul]
    change (𝓕 T : RadialL2) - z • (𝓕 (g.toLp 2 volume) : RadialL2) = _
    rw [SchwartzMap.toLp_fourier_eq]
  change ‖T - z • g.toLp 2 volume‖ ^ 2 = _
  rw [← Lp.norm_fourier_eq (T - z • g.toLp 2 volume)]
  change ‖H‖ ^ 2 = _
  rw [norm_sq_radialL2, hH]
  have hT := radialFourierOperator_fourier ϑ w (g.toLp 2 volume)
  rw [SchwartzMap.toLp_fourier_eq] at hT
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (𝓕 T : RadialL2) (z • F), Lp.coeFn_smul z F, hT,
    (𝓕 g : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume] with ξ hsub hsmul hfreq hF
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hfreq]
  change ‖radialMultiplier ϑ w ξ * F ξ - z * F ξ‖ ^ 2 = _
  rw [← sub_mul, norm_mul, mul_pow, hF]

theorem radialFree_atTop_uniform (ϑ : Cutoff) (v : Space3) {lo : ℝ} (hlo : 0 < lo)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ w ≥ lo,
      let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
      ‖radialFourierOperator ϑ w g - Complex.I • g‖ < ε := by
  let g := fun t => freeRadialSchwartz ϑ v t hf hfs
  let K := radialMultiplierBound ϑ + 1
  let L := ∫ y, ‖f y‖ ^ 2
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ K := add_nonneg (radialMultiplierBound_nonneg ϑ) zero_le_one
  have hc (w ξ : ℝ) : ‖radialMultiplier ϑ w ξ - Complex.I‖ ≤ K := by
    have hh := norm_sub_le (radialMultiplier ϑ w ξ) Complex.I
    rw [Complex.norm_I] at hh
    exact hh.trans (add_le_add (norm_radialMultiplier_le ϑ w ξ) le_rfl)
  let δ := ε / (2 * Real.sqrt (L + 1))
  have hs : 0 < Real.sqrt (L + 1) := Real.sqrt_pos.mpr (by positivity)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hs)
  obtain ⟨R, hR⟩ := radialMultiplier_small_atBot_uniform ϑ hlo hδ
  obtain ⟨C, hC, htail⟩ := freeRadialColumn_fourier_wrong_tail ϑ v hab
    (hf.of_le (by simp)) hfs R
  refine eventually_atTop.mpr ⟨2 + K^2 * C / (ε^2 / 2), fun t ht w hw => ?_⟩
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  change ‖radialFourierOperator ϑ w ((g t).toLp 2 volume) - Complex.I • (g t).toLp 2 volume‖ < ε
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [radialFreeL2_error_sq]
  let F : 𝓢(ℝ, ℂ) := 𝓕 (g t)
  let e := fun ξ => ‖radialMultiplier ϑ w ξ - Complex.I‖ ^ 2 * ‖F ξ‖ ^ 2
  have hFi : Integrable (fun ξ => ‖F ξ‖ ^ 2) := (F.memLp 2 volume).integrable_norm_pow (by norm_num)
  have hei : Integrable e := by
    refine (hFi.const_mul (K^2)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((((continuous_radialMultiplier ϑ w).sub continuous_const).norm.pow 2).mul
        (F.continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc w ξ) 2) (sq_nonneg _)
  have hmass : (∫ ξ, ‖F ξ‖ ^ 2) = L := by
    unfold F
    rw [SchwartzMap.integral_norm_sq_fourier]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      change ‖freeRadialColumn ϑ v f t y‖ ^ 2 = _
      rw [freeRadialColumn, norm_mul, show ‖cis (-(t * (momentumAt ϑ v y).1))‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _, one_mul])
  have hlow : (∫ ξ in Iic R, e ξ) ≤ δ^2 * L := by
    have hbound := setIntegral_mono_on hei.integrableOn (hFi.const_mul (δ^2)).integrableOn
      measurableSet_Iic (fun ξ hξ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hR ξ hξ w hw).le 2) (sq_nonneg ‖F ξ‖))
    rw [integral_const_mul] at hbound
    have hle : (∫ ξ in Iic R, ‖F ξ‖ ^ 2) ≤ L := by
      rw [← hmass]
      exact setIntegral_le_integral hFi (Eventually.of_forall fun _ => sq_nonneg _)
    exact hbound.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  have hhigh : (∫ ξ in Ioi R, e ξ) ≤ K^2 * (C / t) := by
    have hbound := setIntegral_mono_on hei.integrableOn (hFi.const_mul (K^2)).integrableOn
      (measurableSet_Ioi (a := R)) (fun ξ _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc w ξ) 2) (sq_nonneg ‖F ξ‖))
    rw [integral_const_mul] at hbound
    have hh : (∫ ξ in Ioi R, ‖F ξ‖ ^ 2) ≤ C / t := by
      change (∫ ξ in Ioi R, ‖𝓕 (g t : ℝ → ℂ) ξ‖ ^ 2) ≤ _
      exact htail t ht₀
    exact hbound.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  change (∫ ξ, e ξ) < ε^2
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := R),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hei.integrableOn hei.integrableOn]
  have hd : δ^2 * L ≤ ε^2 / 4 := by
    dsimp [δ]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hden : 0 < (2 : ℝ)^2 * (L + 1) := by positivity
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ε]
  have hh : K^2 * (C / t) < ε^2 / 2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ ht₀).mpr
    have hε₂ : 0 < ε^2 / 2 := by positivity
    have := (div_lt_iff₀ hε₂).mp (show K^2 * C / (ε^2 / 2) < t by linarith)
    simpa only [mul_comm] using this
  linarith [sq_pos_of_pos hε]

private theorem radialMultiplier_neg (ϑ : Cutoff) (w ξ : ℝ) :
    radialMultiplier ϑ w (-ξ) = -radialMultiplier ϑ w ξ := by
  rw [radialMultiplier_eq_sine, radialMultiplier_eq_sine]
  simp only [ Real.sin_neg, mul_neg, neg_div, integral_neg, Complex.ofReal_mul,
    Complex.ofReal_neg, mul_neg]
  ring

private theorem uniform_cis_conj_radial (t : ℝ) : conj (cis t) = cis (-t) := by
  have hc (u : ℝ) : cis u = (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
    rw [cis, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  simp only [hc, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem fourier_freeRadial_conj (ϑ : Cutoff) (v : Space3) (f : ℝ → ℂ) (t ξ : ℝ) :
    𝓕 (freeRadialColumn ϑ v f t) ξ =
      conj (𝓕 (freeRadialColumn ϑ v (fun y => conj (f y)) (-t)) (-ξ)) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, ← integral_conj, freeRadialColumn, smul_eq_mul]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hcis (s : ℝ) : Complex.exp ((s : ℂ) * Complex.I) = cis s := by rw [cis, mul_comm]
  have hstar (s : ℝ) : star (cis s) = cis (-s) := uniform_cis_conj_radial s
  simp only [hcis, map_mul, starRingEnd_apply, hstar, star_star]
  congr 3 <;> ring

theorem radialFree_atBot_uniform (ϑ : Cutoff) (v : Space3) {lo : ℝ} (hlo : 0 < lo)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atBot, ∀ w ≥ lo,
      let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
      ‖radialFourierOperator ϑ w g - (-Complex.I) • g‖ < ε := by
  have hf' : ContDiff ℝ ∞ (fun y => conj (f y)) := Complex.conjCLE.contDiff.comp hf
  have hfs' : ∀ y ∉ Ioo a b, conj (f y) = 0 := fun y hy => by rw [hfs y hy, map_zero]
  have hplus := (tendsto_neg_atBot_atTop (G := ℝ)).eventually
    (radialFree_atTop_uniform ϑ v hlo hab hf' hfs' hε)
  filter_upwards [hplus] with t ht w hw
  refine (lt_of_eq_of_lt ?_ (ht w hw))
  symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let F := freeRadialSchwartz ϑ v t hf hfs
  let G := freeRadialSchwartz ϑ v (-t) hf' hfs'
  change ‖radialFourierOperator ϑ w (G.toLp 2 volume) - Complex.I • G.toLp 2 volume‖ ^ 2 =
    ‖radialFourierOperator ϑ w (F.toLp 2 volume) - (-Complex.I) • F.toLp 2 volume‖ ^ 2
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

/-- The future strong limit on compact smooth half-densities. -/
theorem radialFourierOperator_free_atTop (ϑ : Cutoff) (v : Space3) {w : ℝ} (hw : 0 < w)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) :
    Tendsto (fun t : ℝ =>
      let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
      radialFourierOperator ϑ w g - Complex.I • g) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [radialFree_atTop_uniform ϑ v hw hab hf hfs hε] with t ht
  simpa only [dist_zero_right] using ht w le_rfl

/-- The past strong limit on compact smooth half-densities. -/
theorem radialFourierOperator_free_atBot (ϑ : Cutoff) (v : Space3) {w : ℝ} (hw : 0 < w)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) :
    Tendsto (fun t : ℝ =>
      let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
      radialFourierOperator ϑ w g - (-Complex.I) • g) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [radialFree_atBot_uniform ϑ v hw hab hf hfs hε] with t ht
  simpa only [dist_zero_right] using ht w le_rfl

end QG.Scalar.Scattering
