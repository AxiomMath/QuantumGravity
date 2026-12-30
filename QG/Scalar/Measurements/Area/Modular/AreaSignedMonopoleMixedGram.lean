import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleReflectedEnergy
import QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The mixed real Gram of the signed degree-zero physical inverse. -/

noncomputable section

open Filter MeasureTheory Set FourierTransform QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff ComplexConjugate FourierTransform

namespace QG.Scalar.Laboratory

open private LineData LineData.mk fourier_deriv_improper smoothList_line_data from
  QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private signedTransform1_product from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole

private def mixedAbel (ε ξ d : ℝ) : ℂ :=
  Complex.exp ((-(ε : ℂ) + Complex.I * (d : ℂ)) * (ξ : ℂ))

private theorem mixedAbel_norm (ε ξ d : ℝ) :
    ‖mixedAbel ε ξ d‖ = Real.exp (-ε * ξ) := by
  simp [mixedAbel, Complex.norm_exp, Complex.mul_re, Complex.add_re, Complex.neg_re]

private theorem mixedAbel_integral {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    (∫ ξ in Ioi (0 : ℝ), mixedAbel ε ξ d) =
      Complex.I / ((d : ℂ) + Complex.I * (ε : ℂ)) := by
  let z : ℂ := -(ε : ℂ) + Complex.I * (d : ℂ)
  have hz : z.re < 0 := by simpa [z, Complex.add_re, Complex.neg_re, Complex.mul_re] using neg_lt_zero.mpr hε
  change (∫ ξ in Ioi (0 : ℝ), Complex.exp (z * (ξ : ℂ))) = _
  rw [integral_exp_mul_complex_Ioi hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div]
  have hI : Complex.I * z = -((d : ℂ) + Complex.I * (ε : ℂ)) := by
    dsimp [z]
    linear_combination (d : ℂ) * Complex.I_sq
  have hz' : z ≠ 0 := by intro he; simp [he] at hz
  have hd : (d : ℂ) + Complex.I * (ε : ℂ) ≠ 0 := by
    intro he
    exact (mul_ne_zero Complex.I_ne_zero hz') (by rw [hI, he, neg_zero])
  field_simp [hz', hd]
  linear_combination -hI

private theorem mixedProfileFourier {f g : ℝ → ℝ} (hf : Integrable f) (hg : LineData g)
    {ε ξ : ℝ} (hξ : 0 < ξ) :
    (Real.exp (-ε * ξ) : ℂ) * ((ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ) =
      (-Complex.I / (2 * (Real.pi : ℂ))) *
      ∫ z : ℝ × ℝ, ((f z.1 * deriv g z.2 : ℝ) : ℂ) * mixedAbel ε ξ (z.1 - z.2)
        ∂((volume : Measure ℝ).prod volume) := by
  let F (r : ℝ) : ℂ := (f r : ℂ) * cis (ξ*r)
  let G (v : ℝ) : ℂ := ((deriv g v : ℝ) : ℂ) * cis (-ξ*v)
  let s := (Real.sqrt (2 * Real.pi) : ℂ)
  have hs : s ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne'
  have hs2 : s^2 = (2 * (Real.pi : ℂ)) := by
    dsimp only [s]
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
  have hf' : conj (transform1 f ξ) = (∫ r, F r) / s := by
    rw [transform1_of_integrable hf, map_div₀, ← integral_conj]
    congr 1
    · apply integral_congr_ae
      exact .of_forall fun r => by
        simp only [F, map_mul, Complex.conj_ofReal, cis, ← Complex.exp_conj, Complex.conj_I,
          neg_mul]
        push_cast
        ring_nf
    · exact Complex.conj_ofReal _
  have hgData := hg
  obtain ⟨hgs, _, _, hgi, hgpos, hgneg⟩ := hgData
  have hg' := fourier_deriv_improper hgs hgi hgpos hgneg hξ.ne'
  rw [Real.fourier_real_eq_integral_exp_smul] at hg'
  have he : (∫ v, G v) = ((ξ : ℂ) * Complex.I) * s * transform1 g ξ := by
    rw [← hg']
    apply integral_congr_ae
    refine .of_forall fun v => ?_
    have hq : -2 * Real.pi * v * (ξ / (2 * Real.pi)) = -ξ*v := by
      field_simp [Real.pi_ne_zero]
    simp only [G, cis, hq, smul_eq_mul]
    rw [mul_comm Complex.I, mul_comm ((deriv g v : ℝ) : ℂ)]
  have hg'' : (ξ : ℂ) * transform1 g ξ = -Complex.I * (∫ v, G v) / s := by
    rw [he]
    rw [show -Complex.I * ((ξ : ℂ) * Complex.I * s * transform1 g ξ) =
      s * ((-Complex.I * Complex.I) * ((ξ : ℂ) * transform1 g ξ)) by ring,
      mul_div_cancel_left₀ _ hs, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hprod (z : ℝ × ℝ) :
      ((f z.1 * deriv g z.2 : ℝ) : ℂ) * mixedAbel ε ξ (z.1 - z.2) =
      (Real.exp (-ε * ξ) : ℂ) * (F z.1 * G z.2) := by
    simp only [mixedAbel, F, G, cis, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_mul_mul_comm, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hprod, integral_const_mul, integral_prod_mul, hf']
  rw [mul_comm (ξ : ℂ), mul_assoc, hg'']
  rw [← hs2]
  ring

private theorem mixedProfileAbelIntegral {f g : ℝ → ℝ} (hf : LineData f) (hfi : Integrable f)
    (hg : LineData g) {ε : ℝ} (hε : 0 < ε) :
    (∫ ξ in Ioi (0 : ℝ), (Real.exp (-ε * ξ) : ℂ) *
      ((ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ)) =
      (1 / (2 * (Real.pi : ℂ))) *
      ∫ z : ℝ × ℝ, ((f z.1 * deriv g z.2 : ℝ) : ℂ) /
        (((z.1 - z.2 : ℝ) : ℂ) + Complex.I * (ε : ℂ))
        ∂((volume : Measure ℝ).prod volume) := by
  let K (ξ : ℝ) (z : ℝ × ℝ) : ℂ :=
    ((f z.1 * deriv g z.2 : ℝ) : ℂ) * mixedAbel ε ξ (z.1 - z.2)
  have hfData := hf
  obtain ⟨hfs, _, _, _, _, _⟩ := hfData
  have hgData := hg
  obtain ⟨hgs, _, _, hgi, _, _⟩ := hgData
  have hFi : Integrable (fun z : ℝ × ℝ => ‖f z.1‖ * ‖deriv g z.2‖)
      ((volume : Measure ℝ).prod volume) := hfi.norm.mul_prod hgi.norm
  have hE := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
  have hK : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi 0)).prod ((volume : Measure ℝ).prod volume)) := by
    refine (hE.mul_prod hFi).mono' ?_ (.of_forall fun p => ?_)
    · have hfC := hfs.continuous
      have hgC := hgs.continuous_deriv_one
      unfold Function.uncurry K mixedAbel
      exact (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        ((f p.2.1 * deriv g p.2.2 : ℝ) : ℂ) *
        Complex.exp ((-(ε : ℂ) + Complex.I * ((p.2.1-p.2.2 : ℝ) : ℂ)) * (p.1 : ℂ)))).aestronglyMeasurable
    · change ‖K p.1 p.2‖ ≤ Real.exp (-ε*p.1) * (‖f p.2.1‖ * ‖deriv g p.2.2‖)
      simp only [K, norm_mul, Complex.norm_real, mixedAbel_norm]
      rw [mul_comm]
  calc
    _ = (-Complex.I / (2 * (Real.pi : ℂ))) * ∫ ξ in Ioi (0 : ℝ),
        ∫ z, K ξ z ∂((volume : Measure ℝ).prod volume) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun ξ hξ => mixedProfileFourier hfi hg hξ)
    _ = _ := by
      rw [integral_integral_swap hK, ← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun z => ?_
      simp only [K, integral_const_mul, mixedAbel_integral hε, ← mul_div_assoc]
      ring_nf
      rw [Complex.I_sq]
      ring

private theorem mixedProfileHalfGram {f g : ℝ → ℝ} (hf : LineData f) (hfi : Integrable f)
    (hg : LineData g) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r v, f r ≠ 0 → deriv g v ≠ 0 → δ ≤ |r-v|) :
    (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ) =
      ((1 / (2 * Real.pi) * ∫ r, ∫ v, f r * deriv g v / (r-v) : ℝ) : ℂ) := by
  have hfData := hf
  obtain ⟨hfs, _, _, _, _, _⟩ := hfData
  have hgData := hg
  obtain ⟨hgs, _, _, hgi, _, _⟩ := hgData
  let U (ξ : ℝ) := (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ
  let K (ε : ℝ) (z : ℝ × ℝ) : ℂ :=
    ((f z.1 * deriv g z.2 : ℝ) : ℂ) / (((z.1-z.2 : ℝ) : ℂ) + Complex.I * (ε : ℂ))
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hl : Tendsto (fun ε : ℝ => ∫ ξ in Ioi (0 : ℝ), (Real.exp (-ε * ξ) : ℂ) * U ξ)
      (𝓝[>] 0) (𝓝 (∫ ξ in Ioi (0 : ℝ), U ξ)) := by
    have hU : IntegrableOn U (Ioi 0) := (signedTransform1_product hf hg).integrableOn
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖U ξ‖) ?_ ?_ hU.norm ?_
    · exact .of_forall fun ε => (by fun_prop : Continuous (fun ξ : ℝ =>
        (Real.exp (-ε * ξ) : ℂ))).aestronglyMeasurable.mul hU.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with ξ hξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < ε from hε).le) hξ.le))
    · exact .of_forall fun ξ => by
        have hc : Continuous (fun ε : ℝ => (Real.exp (-ε * ξ) : ℂ) * U ξ) := by fun_prop
        have ht : Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 _) :=
          hc.continuousAt.mono_left nhdsWithin_le_nhds
        simpa only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using ht
  have hK_bound (ε : ℝ) (z : ℝ × ℝ) :
      ‖K ε z‖ ≤ δ⁻¹ * (‖f z.1‖ * ‖deriv g z.2‖) := by
    by_cases hz : f z.1 * deriv g z.2 = 0
    · simp only [K, hz, Complex.ofReal_zero, zero_div, norm_zero]
      positivity
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hz
    have hZ : δ ≤ ‖(((z.1-z.2 : ℝ) : ℂ) + Complex.I * (ε : ℂ))‖ := by
      refine (hsep _ _ h₁ h₂).trans ?_
      simpa [Complex.add_re, Complex.mul_re] using
        (Complex.abs_re_le_norm (((z.1-z.2 : ℝ) : ℂ) + Complex.I * (ε : ℂ)))
    dsimp only [K]
    rw [norm_div, Complex.norm_real, norm_mul, mul_comm δ⁻¹, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hδ hZ
  have hKm (ε : ℝ) : Measurable (K ε) := by
    have hfC := hfs.continuous
    have hgC := hgs.continuous_deriv_one
    unfold K
    fun_prop
  have hDom : Integrable (fun z : ℝ × ℝ => δ⁻¹ * (‖f z.1‖ * ‖deriv g z.2‖)) μ :=
    (hfi.norm.mul_prod hgi.norm).const_mul _
  have hKI : Integrable (K 0) μ := hDom.mono' (hKm 0).aestronglyMeasurable (.of_forall (hK_bound 0))
  have hr : Tendsto (fun ε : ℝ => ∫ z, K ε z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, K 0 z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun ε =>
      (hKm ε).aestronglyMeasurable) (.of_forall fun ε => .of_forall (hK_bound ε)) hDom ?_
    refine .of_forall fun z => ?_
    by_cases hz : f z.1 * deriv g z.2 = 0
    · simpa only [K, hz, Complex.ofReal_zero, zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 0))
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hz
    have hd : z.1 - z.2 ≠ 0 := abs_pos.mp (hδ.trans_le (hsep _ _ h₁ h₂))
    apply ContinuousAt.continuousWithinAt
    have hd' : ((z.1-z.2 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) ≠ 0 := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_ne_zero] using hd
    unfold K
    exact continuousAt_const.div (by fun_prop) hd'
  have he := tendsto_nhds_unique hl ((hr.const_mul (1 / (2 * (Real.pi : ℂ)))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (mixedProfileAbelIntegral hf hfi hg (show 0 < ε from hε)).symm))
  rw [he, integral_prod _ hKI]
  simp only [K, Complex.ofReal_zero, mul_zero, add_zero]
  push_cast
  congr 1
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub]

private def reflectedMixedKernel (x y : ℝ) : ℝ := 1 / (4 * Real.cosh ((x-y)/2)^2)

private def reflectedPrimitive (x y : ℝ) : ℝ :=
  (Real.exp x / (1 + Real.exp x)) * ((1 - Real.exp y) / (Real.exp x + Real.exp y))

open private areaLogit_exp_cosh from QG.Scalar.Measurements.Area.Modular.AreaReflectedLogit
open private areaLogit_exterior_den_ne from QG.Scalar.Measurements.Area.Modular.AreaReflectedLogitEnergy

private theorem reflectedPrimitive_deriv (x y : ℝ) :
    HasDerivAt (reflectedPrimitive x) (-reflectedMixedKernel x y) y := by
  have hy := Real.hasDerivAt_exp y
  have hd : Real.exp x + Real.exp y ≠ 0 := by positivity
  have hp : 1 + Real.exp x ≠ 0 := by positivity
  have hc : Real.cosh ((x-y)/2) ≠ 0 := (Real.cosh_pos _).ne'
  refine (((hasDerivAt_const y (1 : ℝ)).sub hy).div
    ((hasDerivAt_const y (Real.exp x)).add hy) hd |>.const_mul _).congr_deriv ?_
  simp only [reflectedMixedKernel, Pi.add_apply, Pi.sub_apply, zero_add, zero_sub]
  have he : 4 * Real.cosh ((x-y)/2)^2 * (Real.exp x * Real.exp y) =
      (Real.exp x + Real.exp y)^2 := by
    linear_combination areaLogit_exp_cosh x y
  field_simp [hd, hp, hc]
  linear_combination -(1 + Real.exp x) * he

private theorem reflectedPrimitive_eq {a b : ℝ} (hab : a < b) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    areaLogitJacobian a b 1 x / (areaLogitRadius a b 1 x - areaLogitRadius a b (-1) y) =
      reflectedPrimitive x y := by
  have hu : 1 + Real.exp x ≠ 0 := by positivity
  have hv := areaLogit_exterior_den_ne hy
  have hsum : Real.exp x + Real.exp y ≠ 0 := by positivity
  have hba := (sub_pos.mpr hab).ne'
  simp only [areaLogitRadius, one_mul, neg_one_mul, areaLogitJacobian]
  have hv' : 1 + -Real.exp y ≠ 0 := by simpa using hv
  rw [areaProjectiveRadius_sub a b hu hv', sub_neg_eq_add]
  unfold reflectedPrimitive
  field_simp [hu, hv', hsum, hba]
  ring

private theorem reflectedDerivative_kernel {a b : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hqK : HasCompactSupport q) (x : ℝ) :
    areaLogitJacobian a b 1 x * (∫ v, deriv (areaReflectedLogitProfile a b q) v /
        (areaLogitRadius a b 1 x - v)) = ∫ y, q y * reflectedMixedKernel x y := by
  let D (v : ℝ) := deriv (areaReflectedLogitProfile a b q) v / (areaLogitRadius a b 1 x - v)
  have hres : (∫ v in Iio a ∪ Ioi b, D v) = ∫ v, D v := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) a, Measure.ae_ne (volume : Measure ℝ) b]
      with v hva hvb hv
    have hi : v ∈ Ioo a b := ⟨lt_of_le_of_ne (le_of_not_gt fun h => hv (Or.inl h)) hva.symm,
      lt_of_le_of_ne (le_of_not_gt fun h => hv (Or.inr h)) hvb⟩
    simp [D, areaReflectedLogitProfile_deriv_zero hi]
  have hm : MeasurableSet (({0} : Set ℝ)ᶜ) := (measurableSet_singleton _).compl
  have hchange := integral_image_eq_integral_abs_deriv_smul hm
    (fun y hy => (areaLogitRadius_deriv a b (-1) y (areaLogit_exterior_den_ne (by simpa using hy))).hasDerivWithinAt)
    (areaLogitRadius_exterior_injOn hab) D
  rw [areaLogitRadius_exterior_image hab] at hchange
  have hcomp : areaLogitJacobian a b 1 x * (∫ v, D v) =
      ∫ y in ({0} : Set ℝ)ᶜ, reflectedPrimitive x y * deriv q y := by
    rw [← hres, hchange, ← integral_const_mul]
    refine setIntegral_congr_fun hm fun y hy => ?_
    have hy' : y ≠ 0 := by simpa using hy
    have hJ : areaLogitJacobian a b (-1) y < 0 := by
      simp only [areaLogitJacobian]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hab)
        (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)))
        (sq_pos_of_ne_zero (areaLogit_exterior_den_ne hy'))
    have hp := areaReflectedLogitProfile_pullback_deriv hab (hq.differentiable (by simp)) hy'
    simp only [smul_eq_mul, D, abs_of_neg hJ]
    rw [← mul_div_assoc, mul_comm (-areaLogitJacobian a b (-1) y), mul_neg, hp, neg_neg,
      mul_div_left_comm, reflectedPrimitive_eq hab x hy', mul_comm (deriv q y)]
  change areaLogitJacobian a b 1 x * (∫ v, D v) = _
  rw [hcomp, setIntegral_eq_integral_of_ae_compl_eq_zero]
  · have hpC : Continuous (reflectedPrimitive x) :=
      continuous_iff_continuousAt.mpr fun y => (reflectedPrimitive_deriv x y).continuousAt
    have hkC : Continuous (reflectedMixedKernel x) :=
      continuous_const.div (by fun_prop) (fun _ => by positivity)
    have h₁ : Integrable (reflectedPrimitive x * deriv q) :=
      (hpC.mul hq.continuous_deriv_one).integrable_of_hasCompactSupport hqK.deriv.mul_left
    have h₂ : Integrable ((fun y => -reflectedMixedKernel x y) * q) :=
      (hkC.neg.mul hq.continuous).integrable_of_hasCompactSupport hqK.mul_left
    have h₃ : Integrable (reflectedPrimitive x * q) :=
      (hpC.mul hq.continuous).integrable_of_hasCompactSupport hqK.mul_left
    rw [integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun y _ => reflectedPrimitive_deriv x y) (fun y _ => (hq.differentiable (by simp) y).hasDerivAt)
      h₁ h₂ h₃]
    simp_rw [neg_mul, integral_neg, neg_neg, mul_comm]
  · exact (Measure.ae_ne (volume : Measure ℝ) 0).mono (fun y hy hy' =>
      False.elim (hy (by simpa using hy')))

private theorem areaLogit_interior_image {a b : ℝ} (hab : a < b) :
    areaLogitRadius a b 1 '' univ = Ioo a b := by
  ext r
  constructor
  · rintro ⟨x, -, rfl⟩
    exact areaLogitRadius_mem_interval hab x
  · intro hr
    let w := (r-a)/(b-r)
    have hw : 0 < w := div_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)
    refine ⟨Real.log w, trivial, ?_⟩
    simp only [areaLogitRadius, one_mul, Real.exp_log hw, areaProjectiveRadius, w]
    have hb : b-r ≠ 0 := (sub_pos.mpr hr.2).ne'
    have he : 1 + (r-a)/(b-r) = (b-a)/(b-r) := by
      field_simp [hb]
      ring
    rw [he]
    field_simp [hb, (sub_pos.mpr hab).ne']
    ring

private theorem areaLogit_interior_injOn {a b : ℝ} (hab : a < b) :
    InjOn (areaLogitRadius a b 1) univ := by
  intro x _ y _ h
  have hx := areaProjectiveRadius_coordinate hab (u := Real.exp x) (by positivity)
  have hy := areaProjectiveRadius_coordinate hab (u := Real.exp y) (by positivity)
  simp only [areaLogitRadius, one_mul] at h
  rw [h] at hx
  exact Real.exp_injective (hx.symm.trans hy)

private theorem mixedGram_coordinate {a b : ℝ} (hab : a < b) {f q : ℝ → ℝ}
    (hf : tsupport f ⊆ Ioo a b) (hq : ContDiff ℝ 1 q) (hqK : HasCompactSupport q) :
    (∫ r, ∫ v, f r * deriv (areaReflectedLogitProfile a b q) v / (r-v)) =
      ∫ x, f (areaLogitRadius a b 1 x) * ∫ y, q y * reflectedMixedKernel x y := by
  let D (r : ℝ) := ∫ v, f r * deriv (areaReflectedLogitProfile a b q) v / (r-v)
  have hres : (∫ r in Ioo a b, D r) = ∫ r, D r := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (.of_forall fun r hr => ?_)
    simp [D, image_eq_zero_of_notMem_tsupport (fun hs => hr (hf hs))]
  have hchange := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (areaLogitRadius_deriv a b 1 x (by positivity)).hasDerivWithinAt)
    (areaLogit_interior_injOn hab) D
  rw [areaLogit_interior_image hab, Measure.restrict_univ] at hchange
  change (∫ r, D r) = _
  rw [← hres, hchange]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hJ : 0 ≤ areaLogitJacobian a b 1 x := by
    unfold areaLogitJacobian
    positivity [sub_pos.mpr hab]
  simp only [smul_eq_mul, abs_of_nonneg hJ, D, mul_div_assoc, integral_const_mul]
  rw [mul_left_comm, reflectedDerivative_kernel hab hq hqK]

/-- The actual installed compact scalar monopole paired with the physical negative reflection.
Both orders have the same real value, with the angular and Fourier normalization included. -/
theorem areaSignedMonopole_reflected_mixedGram {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : QG.Canonical.Null.FlatInverse e H I) {f q : ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfS : tsupport f ⊆ I.range)
    (hY : smoothList (scalarMonopole f) I.range)
    (hq : ContDiff ℝ 1 q) (hqS : ∀ y, R < |y| → q y = 0) :
    let F := B.test (scalarMonopole f)
    let G := scalarMonopoleSignedAmp c H I (areaReflectedLogitProfile I.A I.B q)
    let value : ℝ := 1 / (Real.pi * c.hbar) *
      ∫ x, f (areaLogitRadius I.A I.B 1 x) * ∫ y, q y / (4 * Real.cosh ((x-y)/2)^2)
    pairAmp F G = (value : ℂ) ∧ pairAmp G F = (value : ℂ) := by
  let g := areaReflectedLogitProfile I.A I.B q
  have hab : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  have hg := areaReflectedLogitProfile_lineData hab hq hqS
  obtain ⟨K, hK, _, hFK⟩ := hY.1
  have hfK : HasCompactSupport f := by
    apply hK.of_isClosed_subset isClosed_closure
    change tsupport f ⊆ K
    simpa only [scalarMonopole_at_mode] using hFK scalarMonopoleMode
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfK
  have hqK : HasCompactSupport q := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    intro y hy
    refine hqS y (lt_of_not_ge ?_)
    exact fun h => hy (abs_le.mp h)
  obtain ⟨δ, hδ, hδS⟩ := hfK.exists_thickening_subset_open isOpen_Ioo hfS
  have hsep (r v : ℝ) (hr : f r ≠ 0) (hv : deriv g v ≠ 0) : δ ≤ |r-v| := by
    by_contra! hn
    have hm : v ∈ I.range := hδS (Metric.mem_thickening_iff.mpr
      ⟨r, subset_tsupport _ hr, by simpa only [Real.dist_eq, abs_sub_comm v r] using hn⟩)
    exact hv (areaReflectedLogitProfile_deriv_zero hm q)
  have hfd := (smoothList_line_data hY scalarMonopoleMode).1
  rw [scalarMonopole_at_mode] at hfd
  obtain ⟨hgc, hgm, hgdm, hgdi, hgp, hgn⟩ := hg
  have hmixed := mixedProfileHalfGram hfd hfi (LineData.mk hgc hgm hgdm hgdi hgp hgn) hδ hsep
  rw [mixedGram_coordinate hab hfS hq hqK] at hmixed
  have hconj : conj (modeFourierPair (scalarMonopole g) (scalarMonopole f) scalarMonopoleMode) =
      (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ) := by
    simp only [modeFourierPair, scalarMonopole_at_mode, ← integral_conj, map_mul,
      Complex.conj_ofReal, starRingEnd_self_apply]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  let F := B.test (scalarMonopole f)
  let G := scalarMonopoleSignedAmp c H I g
  let value : ℝ := 1 / (Real.pi * c.hbar) *
    ∫ x, f (areaLogitRadius I.A I.B 1 x) * ∫ y, q y / (4 * Real.cosh ((x-y)/2)^2)
  change pairAmp F G = (value : ℂ) ∧ pairAmp G F = (value : ℂ)
  have hFG : pairAmp F G = (value : ℂ) := by
    change pairAmp (B.test (scalarMonopole f)) (scalarMonopoleSignedAmp c H I g) = _
    rw [← QG.Boson.pair_conj, scalarMonopoleSignedAmp_test_gram B
      ⟨hgc, hgm, hgdm, hgdi, hgp, hgn⟩ hf hfS hY, map_div₀, map_mul, map_ofNat,
      Complex.conj_ofReal, hconj, hmixed]
    simp only [reflectedMixedKernel, mul_one_div, value]
    push_cast
    field_simp [Real.pi_ne_zero, c.quantum.ne']
  exact ⟨hFG, (QG.Boson.pair_conj F G).symm.trans (by rw [hFG, Complex.conj_ofReal])⟩

private theorem reflectedKernel_beta (p : ℝ) :
    (∫ y : ℝ, cis (-p*y) * (reflectedMixedKernel y 0 : ℂ)) =
      Complex.betaIntegral (1 - Complex.I * (p : ℂ)) (1 + Complex.I * (p : ℂ)) := by
  let u := areaLogitRadius 0 1 1
  let ip := Complex.I * (p : ℂ)
  let k (r : ℝ) : ℂ := (r : ℂ) ^ ((1 - ip) - 1) * (1 - (r : ℂ)) ^ ((1 + ip) - 1)
  have h01 : (0 : ℝ) < 1 := by norm_num
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (areaLogitRadius_deriv 0 1 1 x (by positivity)).hasDerivWithinAt)
    (areaLogit_interior_injOn h01) k
  rw [areaLogit_interior_image h01, Measure.restrict_univ] at he
  have hB : Complex.betaIntegral (1 - ip) (1 + ip) = ∫ r in Ioo (0 : ℝ) 1, k r := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  change _ = Complex.betaIntegral (1 - ip) (1 + ip)
  rw [hB, he]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hu : u y ∈ Ioo (0 : ℝ) 1 := areaLogitRadius_mem_interval h01 y
  have hpos : 0 < 1 - u y := sub_pos.mpr hu.2
  have hx : 1 + Real.exp y ≠ 0 := by positivity
  have hu' : (u y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hv' : 1 - (u y : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hlog : Real.log (u y) - Real.log (1 - u y) = y := by
    rw [← Real.log_div hu.1.ne' hpos.ne']
    have huquot := areaProjectiveRadius_coordinate h01 (u := Real.exp y) hx
    simp only [sub_zero] at huquot
    rw [show u y = areaProjectiveRadius 0 1 (Real.exp y) by simp [u, areaLogitRadius],
      huquot, Real.log_exp]
  have hk : k (u y) = cis (-p*y) := by
    dsimp only [k]
    rw [Complex.cpow_def_of_ne_zero hu', Complex.cpow_def_of_ne_zero hv', ← Complex.exp_add,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log hu.1.le,
      ← Complex.ofReal_log hpos.le, cis]
    congr 1
    have hlog' : ((Real.log (u y) : ℝ) : ℂ) - (Real.log (1 - u y) : ℂ) = (y : ℂ) := by
      exact_mod_cast hlog
    push_cast
    linear_combination -ip * hlog'
  have hJ : areaLogitJacobian 0 1 1 y = reflectedMixedKernel y 0 := by
    simp only [areaLogitJacobian, sub_zero, one_mul, reflectedMixedKernel]
    have hc : Real.cosh (y/2) ≠ 0 := (Real.cosh_pos _).ne'
    have hs := areaLogit_exp_cosh y 0
    simp only [sub_zero, Real.exp_zero, mul_one] at hs
    field_simp [hx, hc]
    linear_combination hs
  change cis (-p*y) * (reflectedMixedKernel y 0 : ℂ) = |areaLogitJacobian 0 1 1 y| • k (u y)
  rw [hJ, abs_of_nonneg (by unfold reflectedMixedKernel; positivity), Complex.real_smul, hk, mul_comm]

/-- Unnormalized Lebesgue Fourier transform of the mixed logit covariance kernel.
At frequency zero the multiplier is its continuous value. -/
theorem areaSignedMonopole_reflected_mixedKernel_fourier (p : ℝ) :
    (∫ y : ℝ, cis (-p*y) * ((1 / (4 * Real.cosh (y/2)^2) : ℝ) : ℂ)) =
      ((if p = 0 then 1 else Real.pi * p / Real.sinh (Real.pi * p) : ℝ) : ℂ) := by
  simpa only [reflectedMixedKernel, sub_zero] using (show
    (∫ y : ℝ, cis (-p*y) * (reflectedMixedKernel y 0 : ℂ)) = _ from by
      rw [reflectedKernel_beta]
      by_cases hp : p = 0
      · subst p
        simp only [Complex.ofReal_zero, mul_zero, sub_zero, add_zero]
        exact (Complex.betaIntegral_eval_one_right (u := 1) (by simp)).trans (by norm_num)
      · rw [ite_eq_right hp]
        let z : ℂ := Complex.I * (p : ℂ)
        have hzp : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp)
        have hzre : z.re = 0 := by simp [z, Complex.mul_re]
        change Complex.betaIntegral (1 - z) (1 + z) = _
        have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1-z) (t := 1+z)
          (by simp [Complex.sub_re, hzre]) (by simp [Complex.add_re, hzre])
        have htwo : Complex.Gamma (2 : ℂ) = 1 := by
          norm_num [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
        rw [show 1-z+(1+z) = (2 : ℂ) by ring, htwo, one_mul, mul_comm (Complex.Gamma (1-z)),
          add_comm (1 : ℂ) z, Complex.Gamma_add_one _ hzp, mul_assoc,
          Complex.Gamma_mul_Gamma_one_sub] at h
        rw [add_comm (1 : ℂ) z, ← h, show (Real.pi : ℂ) * z = ((Real.pi*p : ℝ) : ℂ) * Complex.I by
          simp only [z, Complex.ofReal_mul]; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh]
        have hs : Real.sinh (Real.pi * p) ≠ 0 :=
          Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hp)
        push_cast
        dsimp only [z]
        field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hs])

end QG.Scalar.Laboratory
