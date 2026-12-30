import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Group.Prod

/-! The physical monopole Gram under a common logit translation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped Topology ContDiff ComplexConjugate ENNReal Interval

namespace QG.Scalar.Laboratory

open private areaOrbit_band areaInteriorLogitProfile_domain areaMonopoleLogitShift_support
  areaOrbit_shift_deriv areaOrbit_support from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private areaLogit_interior_image areaLogit_interior_injOn mixedProfileAbelIntegral
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleMixedGram
open private LineData LineData.mk line_half_pairing smoothList_line_data
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private scalarMonopoleSignedAmp_compact signedTransform1_product
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole

private theorem interiorJacobian_pos {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 < areaLogitJacobian a b 1 x := by
  simp only [areaLogitJacobian, one_mul]
  positivity [sub_pos.mpr hab, Real.exp_pos x]

private theorem interiorProfile_deriv {a b : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hf : Differentiable ℝ (areaInteriorLogitProfile a b q)) (x : ℝ) :
    deriv (areaInteriorLogitProfile a b q) (areaLogitRadius a b 1 x) *
      areaLogitJacobian a b 1 x = deriv q x := by
  have h := (hf (areaLogitRadius a b 1 x)).hasDerivAt.comp x
    (areaLogitRadius_deriv a b 1 x (by positivity))
  have he : areaInteriorLogitProfile a b q ∘ areaLogitRadius a b 1 = q :=
    funext (areaInteriorLogitProfile_pullback hab q)
  rw [he] at h
  exact h.deriv.symm

private theorem interiorPullback_integral {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (∫ r in Ioo a b, f r) =
      ∫ x, areaLogitJacobian a b 1 x * f (areaLogitRadius a b 1 x) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (areaLogitRadius_deriv a b 1 x (by positivity)).hasDerivWithinAt)
    (areaLogit_interior_injOn hab) f
  rw [areaLogit_interior_image hab, Measure.restrict_univ] at h
  simpa only [smul_eq_mul, abs_of_pos (interiorJacobian_pos hab _)] using h

private theorem interiorGram_installed_affine {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) {f g : ℝ → ℝ} {R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfR : ∀ u, R < |u| → f u = 0)
    (hg : ContDiff ℝ ∞ g) (hgS : ∀ u, S < |u| → g u = 0) (t : ℝ) :
    let F := areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift f t)
    let G := areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift g t)
    pairAmp (areaInteriorMonopoleOrbit B f t) (areaInteriorMonopoleOrbit B g t) =
      2 * (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 F ξ) * transform1 G ξ) / c.hbar := by
  let F := areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift f t)
  let G := areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift g t)
  have hF := (areaInteriorMonopoleOrbit_domain B hf hfR t).1
  have hG := (areaInteriorMonopoleOrbit_domain B hg hgS t).1
  have hFd := (smoothList_line_data hF scalarMonopoleMode).1
  have hGd := (smoothList_line_data hG scalarMonopoleMode).1
  rw [scalarMonopole_at_mode] at hFd hGd
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hFd
  obtain ⟨j₁,j₂,j₃,j₄,j₅,j₆⟩ := hGd
  change pairAmp (areaInteriorMonopoleOrbit B f t) (areaInteriorMonopoleOrbit B g t) = _
  rw [realFrame_pair_congr (areaInteriorMonopoleOrbit_eq_signed B hf hfR t)
    (areaInteriorMonopoleOrbit_eq_signed B hg hgS t),
    scalarMonopoleSignedAmp_gram c H I ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ ⟨j₁,j₂,j₃,j₄,j₅,j₆⟩]
  simp only [modeFourierPair, scalarMonopole_at_mode]

/-- The interior physical imaginary Gram in logit coordinates. The formula
holds at each real common translation with the original angular normalization. -/
theorem areaMonopoleInteriorLogitGram_im {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) {f g : ℝ → ℝ} {R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfR : ∀ u, R < |u| → f u = 0)
    (hg : ContDiff ℝ ∞ g) (hgS : ∀ u, S < |u| → g u = 0) (t : ℝ) :
    (pairAmp (areaInteriorMonopoleOrbit B f t) (areaInteriorMonopoleOrbit B g t)).im =
      (∫ u, deriv f u * g u) / c.hbar := by
  let p := areaMonopoleLogitShift f t
  let q := areaMonopoleLogitShift g t
  let F := areaInteriorLogitProfile I.A I.B p
  let G := areaInteriorLogitProfile I.A I.B q
  have hF := (areaInteriorMonopoleOrbit_domain B hf hfR t).1
  have hG := (areaInteriorMonopoleOrbit_domain B hg hgS t).1
  have hFd := (smoothList_line_data hF scalarMonopoleMode).1
  have hGd := (smoothList_line_data hG scalarMonopoleMode).1
  rw [scalarMonopole_at_mode] at hFd hGd
  have him := (line_half_pairing hFd hGd).1
  have hFc : ContDiff ℝ ∞ F := (areaInteriorLogitProfile_domain (areaOrbit_band I)
    (hf.comp (contDiff_id.add contDiff_const)) (areaMonopoleLogitShift_support hfR t)).2.2.2
  have hlog := interiorPullback_integral (areaOrbit_band I) (fun r => deriv F r * G r)
  have hfull : (∫ r, deriv F r * G r) = ∫ r in Ioo I.A I.B, deriv F r * G r := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact ae_of_all _ fun r hr => by
      simp [G, areaInteriorLogitProfile, show r ∉ Ioo I.A I.B from hr]
  have hchange : (∫ r, deriv F r * G r) = ∫ u, deriv p u * q u := by
    rw [hfull, hlog]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change areaLogitJacobian I.A I.B 1 u *
      (deriv F (areaLogitRadius I.A I.B 1 u) * G (areaLogitRadius I.A I.B 1 u)) = _
    rw [← mul_assoc, mul_comm (areaLogitJacobian I.A I.B 1 u),
      interiorProfile_deriv (areaOrbit_band I) (hFc.differentiable (by simp)),
      show G (areaLogitRadius I.A I.B 1 u) = q u from
        areaInteriorLogitProfile_pullback (areaOrbit_band I) q u]
  have htranslate : (∫ u, deriv p u * q u) = ∫ u, deriv f u * g u := by
    simp_rw [p, areaOrbit_shift_deriv (hf.differentiable (by simp))]
    change (∫ u, deriv f (u + 2 * Real.pi * t) * g (u + 2 * Real.pi * t)) = _
    exact (measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * t)).integral_comp
      (Homeomorph.addRight (2 * Real.pi * t)).measurableEmbedding (fun u => deriv f u * g u)
  rw [interiorGram_installed_affine B hf hfR hg hgS t]
  simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    add_zero]
  change _ / c.hbar = _
  rw [him, hchange, htranslate]

private abbrev lineProduct : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private theorem compactProduct_integrable {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} (hF : Continuous F) {f g : ℝ → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hzero : ∀ r v, f r = 0 ∨ g v = 0 → F (r,v) = 0) :
    Integrable F lineProduct := by
  apply hF.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hf.prod hg)
  intro z hz
  by_cases h₁ : z.1 ∈ tsupport f
  · exact hzero _ _ (Or.inr (image_eq_zero_of_notMem_tsupport fun h₂ => hz ⟨h₁,h₂⟩))
  · exact hzero _ _ (Or.inl (image_eq_zero_of_notMem_tsupport h₁))

private theorem compactDiagonal_integrable {f g K : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    (hK : Measurable K) (hI : ∀ a b : ℝ, IntegrableOn K (Icc a b)) :
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * K (z.1-z.2)) lineProduct := by
  obtain ⟨M, hM⟩ := ((hfK.union hgK).isBounded).subset_closedBall (0 : ℝ)
  obtain ⟨F, hF⟩ := hfK.exists_bound_of_continuous hf
  obtain ⟨G, hG⟩ := hgK.exists_bound_of_continuous hg
  let A := Icc (-M) M
  let B := Icc (-2*M) (2*M)
  let U := B.indicator (fun d => ‖K d‖)
  let V := A.indicator (fun _ => F * G)
  have hU : Integrable U := by
    dsimp only [U]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (hI _ _).norm
  have hV : Integrable V :=
    (continuous_const.integrableOn_Icc (a := -M) (b := M)).integrable_indicator measurableSet_Icc
  have hD : Integrable (fun z : ℝ × ℝ => U (z.1-z.2) * V z.2) lineProduct :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (hU.mul_prod hV)
  refine hD.mono' ((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd) |>.mul
    (hK.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hF₀ := (norm_nonneg _).trans (hF 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  have hD₀ : 0 ≤ U (z.1-z.2) * V z.2 :=
    mul_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
      (indicator_nonneg (fun _ _ => mul_nonneg hF₀ hG₀) _)
  by_cases hfg : f z.1 * g z.2 = 0
  · simpa only [hfg, zero_mul, norm_zero] using hD₀
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hfg
  have ha : z.1 ∈ A := by
    have hm := hM (Or.inl (subset_tsupport _ h₁))
    exact abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hm)
  have hb : z.2 ∈ A := by
    have hm := hM (Or.inr (subset_tsupport _ h₂))
    exact abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hm)
  have hab : z.1 - z.2 ∈ B := by
    rcases ha with ⟨ha₁,ha₂⟩
    rcases hb with ⟨hb₁,hb₂⟩
    exact ⟨by linarith, by linarith⟩
  rw [norm_mul, norm_mul, show U (z.1-z.2) = ‖K (z.1-z.2)‖ by simp [U, hab],
    show V z.2 = F * G by simp [V, hb], mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hF _) (hG _) (norm_nonneg _) hF₀)
    (norm_nonneg _)

private def interiorLogDamped (ε d : ℝ) : ℝ := Real.log (d^2 + ε^2) / 2

private theorem interiorLogDamped_deriv {ε : ℝ} (hε : 0 < ε) (v r : ℝ) :
    HasDerivAt (fun x => interiorLogDamped ε (x-v)) ((r-v) / ((r-v)^2 + ε^2)) r := by
  have hd : HasDerivAt (fun x : ℝ => (x-v)^2 + ε^2) (2*(r-v)) r := by
    convert (((hasDerivAt_id' r).sub_const v).pow 2).add_const (ε^2) using 1
    simp
  have hn : (r-v)^2 + ε^2 ≠ 0 := by positivity
  have he : (2*(r-v) / ((r-v)^2+ε^2))/2 = (r-v) / ((r-v)^2+ε^2) := by ring
  simpa only [interiorLogDamped, he] using (hd.log hn).div_const 2

private theorem interiorLogDamped_IBP {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfK : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    (∫ r, f r * ((r-v) / ((r-v)^2 + ε^2))) =
      - ∫ r, deriv f r * interiorLogDamped ε (r-v) := by
  have hL : Continuous (fun r => interiorLogDamped ε (r-v)) :=
    continuous_iff_continuousAt.mpr fun r => (interiorLogDamped_deriv hε v r).continuousAt
  have hJ : Continuous (fun r : ℝ => (r-v) / ((r-v)^2 + ε^2)) :=
    (continuous_id.sub continuous_const).div (by fun_prop) (fun _ => by positivity)
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun r _ => (hf.differentiable (by simp) r).hasDerivAt)
    (fun r _ => interiorLogDamped_deriv hε v r)
    ((hf.continuous.mul hJ).integrable_of_hasCompactSupport hfK.mul_right)
    ((hf.continuous_deriv_one.mul hL).integrable_of_hasCompactSupport hfK.deriv.mul_right)
    ((hf.continuous.mul hL).integrable_of_hasCompactSupport hfK.mul_right)

private theorem interiorAffineGram_damped {f g : ℝ → ℝ}
    (hf : LineData f) (hg : LineData g) (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ ξ in Ioi (0 : ℝ), (Real.exp (-ε*ξ) : ℂ) *
      ((ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ)).re =
      -(1 / (2 * Real.pi)) *
        ∫ z, deriv f z.1 * deriv g z.2 * interiorLogDamped ε (z.1-z.2) ∂lineProduct := by
  have hf' := hf
  have hg' := hg
  obtain ⟨hfs, _, _, _, _, _⟩ := hf'
  obtain ⟨hgs, _, _, _, _, _⟩ := hg'
  let C := fun z : ℝ × ℝ =>
    ((f z.1 * deriv g z.2 : ℝ) : ℂ) / (((z.1-z.2 : ℝ) : ℂ) + Complex.I * (ε : ℂ))
  let L := fun z : ℝ × ℝ => deriv f z.1 * deriv g z.2 * interiorLogDamped ε (z.1-z.2)
  have hC : Continuous C := by
    have hf₀ := hfs.continuous
    have hg₀ := hgs.continuous_deriv_one
    apply Continuous.div (f := fun z : ℝ × ℝ => ((f z.1 * deriv g z.2 : ℝ) : ℂ))
      (by fun_prop) (by fun_prop)
    intro z hz
    have hi := congrArg Complex.im hz
    simp [Complex.add_im, Complex.mul_im, hε.ne'] at hi
  have hCI : Integrable C lineProduct :=
    compactProduct_integrable hC hfK hgK.deriv fun r v hh => by
      rcases hh with hh | hh <;> simp [C, hh]
  have hL₀ := continuous_iff_continuousAt.mpr fun r =>
    (interiorLogDamped_deriv hε 0 r).continuousAt
  have hL : Continuous L := by
    have hh : Continuous (interiorLogDamped ε) := by simpa only [sub_zero] using hL₀
    have hf₀ := hfs.continuous_deriv_one
    have hg₀ := hgs.continuous_deriv_one
    unfold L
    fun_prop
  have hLI : Integrable L lineProduct :=
    compactProduct_integrable hL hfK.deriv hgK.deriv fun r v hh => by
      rcases hh with hh | hh <;> simp [L, hh]
  have hcRe (z : ℝ × ℝ) :
      (C z).re = (f z.1 * ((z.1-z.2) / ((z.1-z.2)^2+ε^2))) * deriv g z.2 := by
    simp only [C, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, mul_zero, sub_zero, one_mul, add_zero, zero_add, Complex.normSq_apply]
    ring
  rw [mixedProfileAbelIntegral hf (hfs.continuous.integrable_of_hasCompactSupport hfK) hg hε]
  change ((1 / (2 * (Real.pi : ℂ))) * ∫ z, C z ∂lineProduct).re = _
  have hRe : (∫ z, C z ∂lineProduct).re = ∫ z, (C z).re ∂lineProduct := (integral_re hCI).symm
  have hRI : Integrable (fun z => (C z).re) lineProduct := hCI.re
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_div,
    Complex.re_ofReal_mul, hRe, integral_prod_symm _ hRI, integral_prod_symm _ hLI]
  simp_rw [hcRe]
  change (1 / (2 * Real.pi)) * (∫ v, ∫ r, (f r * ((r-v) / ((r-v)^2+ε^2))) * deriv g v) =
    -(1 / (2 * Real.pi)) * ∫ v, ∫ r, (deriv f r * deriv g v) * interiorLogDamped ε (r-v)
  have houter :
      (∫ v, ∫ r, (f r * ((r-v) / ((r-v)^2+ε^2))) * deriv g v) =
        -(∫ v, ∫ r, (deriv f r * deriv g v) * interiorLogDamped ε (r-v)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change (∫ r, (f r * ((r-v) / ((r-v)^2+ε^2))) * deriv g v) =
      - ∫ r, (deriv f r * deriv g v) * interiorLogDamped ε (r-v)
    rw [integral_mul_const, interiorLogDamped_IBP hfs hfK hε, neg_mul, ← integral_mul_const]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun r => by ring)
  rw [houter, mul_neg, neg_mul]

private theorem interiorLogDamped_dom {d ε : ℝ} (hd : d ≠ 0) (hε : 0 < ε)
    (hε₁ : ε < 1) :
    ‖interiorLogDamped ε d‖ ≤ ‖Real.log d‖ + interiorLogDamped 1 d := by
  have hlow : Real.log d ≤ interiorLogDamped ε d := by
    have h := Real.log_le_log (sq_pos_of_ne_zero hd)
      (le_add_of_nonneg_right (sq_nonneg ε) : d^2 ≤ d^2 + ε^2)
    rw [Real.log_pow] at h
    exact (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).2 (by simpa [mul_comm] using h)
  have hup : interiorLogDamped ε d ≤ interiorLogDamped 1 d := by
    unfold interiorLogDamped
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hε.le hε₁.le 2) _)
  have hpos : 0 ≤ interiorLogDamped 1 d := by
    unfold interiorLogDamped
    apply div_nonneg _ (by norm_num)
    exact Real.log_nonneg (by nlinarith [sq_nonneg d])
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hh := neg_le_abs (Real.log d)
    linarith [Real.norm_eq_abs (Real.log d)]
  · exact hup.trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem interiorLogDamped_tendsto {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun ε : ℝ => interiorLogDamped ε d) (𝓝[>] 0) (𝓝 (Real.log d)) := by
  have hc : ContinuousAt (fun ε : ℝ => interiorLogDamped ε d) 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.log (by fun_prop)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using pow_ne_zero 2 hd
  have h₀ : interiorLogDamped 0 d = Real.log d := by
    rw [interiorLogDamped, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.log_pow]
    ring
  exact h₀ ▸ hc.mono_left nhdsWithin_le_nhds

private theorem interior_ae_offDiagonal : ∀ᵐ z ∂lineProduct, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet).2
  exact ae_of_all _ fun r => (Measure.ae_ne volume r).mono fun _ h => h.symm

/-- The real affine covariance is a logarithmic pairing of the two
derivatives. This avoids assigning any value to the diagonal kernel. -/
private theorem interiorAffineGram_log {f g : ℝ → ℝ} (hf : LineData f) (hg : LineData g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) :
    (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ).re =
      -(1 / (2 * Real.pi)) * ∫ z, deriv f z.1 * deriv g z.2 * Real.log (z.1-z.2) ∂lineProduct := by
  let W := fun ξ : ℝ => (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ
  have hW : IntegrableOn W (Ioi 0) := (signedTransform1_product hf hg).integrableOn
  have hL : Tendsto (fun ε : ℝ => ∫ ξ in Ioi (0 : ℝ), (Real.exp (-ε*ξ) : ℂ) * W ξ)
      (𝓝[>] 0) (𝓝 (∫ ξ in Ioi (0 : ℝ), W ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖W ξ‖) ?_ ?_ hW.norm ?_
    · exact .of_forall fun ε => (by fun_prop : Continuous (fun ξ : ℝ =>
        (Real.exp (-ε * ξ) : ℂ))).aestronglyMeasurable.mul hW.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with ξ hξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < ε from hε).le) hξ.le))
    · exact .of_forall fun ξ => by
        have hc : Continuous (fun ε : ℝ => (Real.exp (-ε * ξ) : ℂ) * W ξ) := by fun_prop
        have ht : Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 _) :=
          hc.continuousAt.mono_left nhdsWithin_le_nhds
        simpa only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using ht
  have hf' := hf
  have hg' := hg
  obtain ⟨hfs, _, _, _, _, _⟩ := hf'
  obtain ⟨hgs, _, _, _, _, _⟩ := hg'
  let D := fun d => ‖Real.log d‖ + interiorLogDamped 1 d
  have hC : Continuous (interiorLogDamped 1) := by
    simpa only [sub_zero] using (continuous_iff_continuousAt.mpr fun r =>
      (interiorLogDamped_deriv one_pos 0 r).continuousAt)
  have hD : Measurable D := Real.measurable_log.norm.add hC.measurable
  have hDI (a b : ℝ) : IntegrableOn D (Icc a b) := by
    by_cases hab : a ≤ b
    · have hi : IntegrableOn Real.log (Icc a b) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegral.intervalIntegrable_log' (a := _) (b := _)).1
      exact hi.norm.add hC.integrableOn_Icc
    · simp [Icc_eq_empty hab]
  have hDom := compactDiagonal_integrable hfs.continuous_deriv_one.norm
    hgs.continuous_deriv_one.norm hfK.deriv.norm hgK.deriv.norm hD hDI
  have hR : Tendsto
      (fun ε : ℝ => ∫ z, deriv f z.1 * deriv g z.2 * interiorLogDamped ε (z.1-z.2) ∂lineProduct)
      (𝓝[>] 0) (𝓝 (∫ z, deriv f z.1 * deriv g z.2 * Real.log (z.1-z.2) ∂lineProduct)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ × ℝ => ‖deriv f z.1‖ * ‖deriv g z.2‖ * D (z.1-z.2)) ?_ ?_ hDom ?_
    · exact .of_forall fun ε => by
        have hm : Measurable (interiorLogDamped ε) := by
          unfold interiorLogDamped
          exact (Real.measurable_log.comp ((measurable_id.pow_const 2).add_const (ε^2))).div_const 2
        exact (((hfs.continuous_deriv_one.measurable.comp measurable_fst).mul
          (hgs.continuous_deriv_one.measurable.comp measurable_snd)).mul
          (hm.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hε₁] with ε hε hε₁'
      filter_upwards [interior_ae_offDiagonal] with z hz
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (interiorLogDamped_dom (sub_ne_zero.mpr hz) hε hε₁')
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · exact interior_ae_offDiagonal.mono fun z hz =>
        (interiorLogDamped_tendsto (sub_ne_zero.mpr hz)).const_mul _
  have hl := Complex.continuous_re.continuousAt.tendsto.comp hL
  apply tendsto_nhds_unique hl
  refine (hR.const_mul (-(1 / (2*Real.pi)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (interiorAffineGram_damped hf hg hfK hgK (show 0 < ε from hε)).symm

/-- A translation-invariant logarithmic logit kernel. The odd linear part
of this representative integrates to zero against two compact derivatives. -/
def areaInteriorLogitGramKernel (d : ℝ) : ℝ := Real.log (Real.exp d - 1)

private theorem interiorLogitGramKernel_local (a b : ℝ) :
    IntegrableOn areaInteriorLogitGramKernel (Icc a b) := by
  by_cases hab : a ≤ b
  · have ha : AnalyticOnNhd ℝ (fun d : ℝ => Real.exp d - 1) [[a,b]] :=
      analyticOnNhd_rexp.sub analyticOnNhd_const
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    change IntegrableOn (Real.log ∘ fun d : ℝ => Real.exp d - 1) (Ioc a b) volume
    exact ha.meromorphicOn.intervalIntegrable_log.1
  · simp [Icc_eq_empty hab]

private theorem interiorLogitRadius_log_sub {a b x y : ℝ} (hab : a < b) (hxy : x ≠ y) :
    Real.log (areaLogitRadius a b 1 x - areaLogitRadius a b 1 y) =
      areaInteriorLogitGramKernel (x-y) + (Real.log (b-a) - Real.log (1+Real.exp x)) +
        (y - Real.log (1+Real.exp y)) := by
  have hx : 0 < 1 + Real.exp x := by positivity
  have hy : 0 < 1 + Real.exp y := by positivity
  have hxy' : Real.exp x - Real.exp y ≠ 0 := sub_ne_zero.mpr
    (fun h => hxy (Real.exp_injective h))
  have hh : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x-y)-1) := by
    rw [Real.exp_sub, mul_sub, mul_one, mul_comm (Real.exp y), div_mul_cancel₀ _ (Real.exp_pos y).ne']
  have he : Real.exp (x-y)-1 ≠ 0 := fun h => hxy' (by rw [hh, h, mul_zero])
  simp only [areaLogitRadius, one_mul]
  rw [areaProjectiveRadius_sub a b hx.ne' hy.ne',
    Real.log_div (mul_ne_zero (sub_pos.mpr hab).ne' hxy') (mul_ne_zero hx.ne' hy.ne'),
    Real.log_mul (sub_pos.mpr hab).ne' hxy', Real.log_mul hx.ne' hy.ne', hh,
    Real.log_mul (Real.exp_pos y).ne' he, Real.log_exp, areaInteriorLogitGramKernel]
  ring

private theorem interiorAffineLog_to_chart {a b : ℝ} {p q : ℝ → ℝ}
    (hab : a < b) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    {R S : ℝ} (hpR : ∀ u, R < |u| → p u = 0) (hqS : ∀ u, S < |u| → q u = 0) :
    let F := areaInteriorLogitProfile a b p
    let G := areaInteriorLogitProfile a b q
    (∫ z, deriv F z.1 * deriv G z.2 * Real.log (z.1-z.2) ∂lineProduct) =
      ∫ z, deriv p z.1 * deriv q z.2 * areaInteriorLogitGramKernel (z.1-z.2) ∂lineProduct := by
  let F := areaInteriorLogitProfile a b p
  let G := areaInteriorLogitProfile a b q
  let A := fun r v => deriv F r * deriv G v * Real.log (r-v)
  let J := areaLogitJacobian a b 1
  let P := areaLogitRadius a b 1
  obtain ⟨hKF,hKFI,hFS,hFc⟩ := areaInteriorLogitProfile_domain hab hp hpR
  obtain ⟨hKG,hKGI,hGS,hGc⟩ := areaInteriorLogitProfile_domain hab hq hqS
  have hFK : HasCompactSupport F := hKF.of_isClosed_subset isClosed_closure hFS
  have hGK : HasCompactSupport G := hKG.of_isClosed_subset isClosed_closure hGS
  have hF₀ (r : ℝ) (hr : r ∉ Ioo a b) : deriv F r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hr (hKFI (hFS (tsupport_deriv_subset hh))))
  have hG₀ (r : ℝ) (hr : r ∉ Ioo a b) : deriv G r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hr (hKGI (hGS (tsupport_deriv_subset hh))))
  have hlog (c d : ℝ) : IntegrableOn Real.log (Icc c d) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegral.intervalIntegrable_log' (a := _) (b := _)).1
  have hA : Integrable (fun z : ℝ × ℝ => A z.1 z.2) lineProduct :=
    compactDiagonal_integrable (hFc.continuous_deriv (by simp))
      (hGc.continuous_deriv (by simp)) hFK.deriv hGK.deriv Real.measurable_log hlog
  have hy (r : ℝ) : (∫ v, A r v) = ∫ y, J y * A r (P y) := by
    rw [← interiorPullback_integral hab]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact ae_of_all _ fun v hv => by rw [show A r v = deriv F r * deriv G v * Real.log (r-v) from rfl,
      hG₀ v hv, mul_zero, zero_mul]
  have hx : (∫ r, ∫ v, A r v) = ∫ x, J x * ∫ v, A (P x) v := by
    rw [← interiorPullback_integral hab (fun r => ∫ v, A r v)]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact ae_of_all _ fun r hr => by simp [A, hF₀ r hr]
  have hFJ (u : ℝ) : deriv F (P u) * J u = deriv p u :=
    interiorProfile_deriv hab (hFc.differentiable (by simp)) u
  have hGJ (u : ℝ) : deriv G (P u) * J u = deriv q u :=
    interiorProfile_deriv hab (hGc.differentiable (by simp)) u
  let K := fun z : ℝ × ℝ => deriv p z.1 * deriv q z.2 * areaInteriorLogitGramKernel (z.1-z.2)
  let U := fun r => Real.log (b-a) - Real.log (1+Real.exp r)
  let V := fun v => v - Real.log (1+Real.exp v)
  let E := fun z : ℝ × ℝ => (deriv p z.1 * U z.1) * deriv q z.2
  let D := fun z : ℝ × ℝ => deriv p z.1 * (deriv q z.2 * V z.2)
  have hpC : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have hqC : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have hpK := (areaOrbit_support hpR).deriv
  have hqK := (areaOrbit_support hqS).deriv
  have hpI := hpC.integrable_of_hasCompactSupport (μ := volume) hpK
  have hqI := hqC.integrable_of_hasCompactSupport (μ := volume) hqK
  have hlogDenom : Continuous (fun r => Real.log (1 + Real.exp r)) :=
    (continuous_const.add Real.continuous_exp).log
      (fun r => (add_pos zero_lt_one (Real.exp_pos r)).ne')
  have hU : Continuous U := continuous_const.sub hlogDenom
  have hV : Continuous V := continuous_id.sub hlogDenom
  have hEI : Integrable E lineProduct :=
    ((hpC.mul hU).integrable_of_hasCompactSupport hpK.mul_right).mul_prod hqI
  have hDI : Integrable D lineProduct :=
    hpI.mul_prod ((hqC.mul hV).integrable_of_hasCompactSupport hqK.mul_right)
  have hKI : Integrable K lineProduct :=
    compactDiagonal_integrable hpC hqC hpK hqK
      (Real.measurable_log.comp (Real.measurable_exp.sub_const 1)) interiorLogitGramKernel_local
  have hpZ : (∫ r, deriv p r) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun r => (hp.differentiable (by simp) r).hasDerivAt)
    hpI (hp.continuous.integrable_of_hasCompactSupport (areaOrbit_support hpR))
  have hqZ : (∫ r, deriv q r) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun r => (hq.differentiable (by simp) r).hasDerivAt)
    hqI (hq.continuous.integrable_of_hasCompactSupport (areaOrbit_support hqS))
  change (∫ z, A z.1 z.2 ∂lineProduct) = ∫ z, K z ∂lineProduct
  rw [integral_prod _ hA, hx]
  have hcurve :
      (∫ x, J x * ∫ v, A (P x) v) =
        ∫ x, ∫ y, K (x,y) + E (x,y) + D (x,y) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change J x * (∫ v, A (P x) v) = ∫ y, K (x,y) + E (x,y) + D (x,y)
    rw [hy, ← integral_const_mul]
    refine integral_congr_ae ((Measure.ae_ne (volume : Measure ℝ) x).mono fun y hy₀ => ?_)
    change J x * (J y * (deriv F (P x) * deriv G (P y) * Real.log (P x-P y))) = _
    rw [show J x * (J y * (deriv F (P x) * deriv G (P y) * Real.log (P x-P y))) =
      (deriv F (P x) * J x) * (deriv G (P y) * J y) * Real.log (P x-P y) by ring,
      hFJ, hGJ, show Real.log (P x-P y) =
        areaInteriorLogitGramKernel (x-y) + U x + V y from interiorLogitRadius_log_sub hab hy₀.symm]
    simp only [K, E, D]
    ring
  rw [hcurve]
  have hAll : Integrable (fun z => K z + E z + D z) lineProduct := (hKI.add hEI).add hDI
  rw [integral_integral hAll]
  change (∫ z, (K + E) z + D z ∂lineProduct) = ∫ z, K z ∂lineProduct
  rw [integral_add (hKI.add hEI) hDI]
  change (∫ z, K z + E z ∂lineProduct) + (∫ z, D z ∂lineProduct) = ∫ z, K z ∂lineProduct
  rw [integral_add hKI hEI]
  rw [show (∫ z, E z ∂lineProduct) = (∫ r, deriv p r * U r) * ∫ v, deriv q v from
      integral_prod_mul (fun r => deriv p r * U r) (deriv q), show (∫ z, D z ∂lineProduct) = (∫ r, deriv p r) *
      ∫ v, deriv q v * V v from integral_prod_mul (deriv p) (fun v => deriv q v * V v), hpZ, hqZ, mul_zero, zero_mul, add_zero, add_zero]

/-- The real part of the installed interior Gram is the same logarithmic
pairing for every real common time, in product Lebesgue measure. -/
theorem areaMonopoleInteriorLogitGram_re {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) {f g : ℝ → ℝ} {R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfR : ∀ u, R < |u| → f u = 0)
    (hg : ContDiff ℝ ∞ g) (hgS : ∀ u, S < |u| → g u = 0) (t : ℝ) :
    (pairAmp (areaInteriorMonopoleOrbit B f t) (areaInteriorMonopoleOrbit B g t)).re =
      -(1 / (Real.pi * c.hbar)) *
        ∫ z, deriv f z.1 * deriv g z.2 * areaInteriorLogitGramKernel (z.1-z.2)
          ∂(volume : Measure ℝ).prod volume := by
  let p := areaMonopoleLogitShift f t
  let q := areaMonopoleLogitShift g t
  let F := areaInteriorLogitProfile I.A I.B p
  let G := areaInteriorLogitProfile I.A I.B q
  have hp : ContDiff ℝ ∞ p := hf.comp (contDiff_id.add contDiff_const)
  have hq : ContDiff ℝ ∞ q := hg.comp (contDiff_id.add contDiff_const)
  have hpR := areaMonopoleLogitShift_support hfR t
  have hqS := areaMonopoleLogitShift_support hgS t
  have hI := areaOrbit_band I
  obtain ⟨hKF, _, hFS, _⟩ := areaInteriorLogitProfile_domain hI hp hpR
  obtain ⟨hKG, _, hGS, _⟩ := areaInteriorLogitProfile_domain hI hq hqS
  have hFK : HasCompactSupport F := hKF.of_isClosed_subset isClosed_closure hFS
  have hGK : HasCompactSupport G := hKG.of_isClosed_subset isClosed_closure hGS
  have hFd := (smoothList_line_data (areaInteriorMonopoleOrbit_domain B hf hfR t).1
    scalarMonopoleMode).1
  have hGd := (smoothList_line_data (areaInteriorMonopoleOrbit_domain B hg hgS t).1
    scalarMonopoleMode).1
  rw [scalarMonopole_at_mode] at hFd hGd
  have htranslate :
      (∫ z, deriv p z.1 * deriv q z.2 *
        areaInteriorLogitGramKernel (z.1-z.2) ∂lineProduct) =
      ∫ z, deriv f z.1 * deriv g z.2 * areaInteriorLogitGramKernel (z.1-z.2) ∂lineProduct := by
    let d := 2 * Real.pi * t
    let T := (Homeomorph.addRight d).prodCongr (Homeomorph.addRight d)
    have hT : MeasurePreserving T lineProduct lineProduct :=
      (measurePreserving_add_right (volume : Measure ℝ) d).prod
        (measurePreserving_add_right (volume : Measure ℝ) d)
    calc
      _ = ∫ z, (fun z : ℝ × ℝ => deriv f z.1 * deriv g z.2 *
          areaInteriorLogitGramKernel (z.1-z.2)) (T z) ∂lineProduct := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          simp only [p, q, areaOrbit_shift_deriv (hf.differentiable (by simp)),
            areaOrbit_shift_deriv (hg.differentiable (by simp))]
          change _ = deriv f (z.1+d) * deriv g (z.2+d) *
            areaInteriorLogitGramKernel ((z.1+d)-(z.2+d))
          rw [show z.1 + d - (z.2 + d) = z.1 - z.2 by ring]
      _ = _ := hT.integral_comp T.measurableEmbedding (fun z => deriv f z.1 * deriv g z.2 *
        areaInteriorLogitGramKernel (z.1-z.2))
  rw [interiorGram_installed_affine B hf hfR hg hgS t]
  simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  change 2 * (∫ ξ in Ioi (0 : ℝ),
    (ξ : ℂ) * conj (transform1 F ξ) * transform1 G ξ).re / c.hbar = _
  rw [interiorAffineGram_log hFd hGd hFK hGK, interiorAffineLog_to_chart hI hp hq hpR hqS,
    htranslate]
  ring

/-- The installed physical Gram is invariant under a simultaneous real
logit translation of any two smooth compact monopole profiles. -/
theorem areaMonopoleInteriorLogitGram_shift {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) {f g : ℝ → ℝ} {R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfR : ∀ u, R < |u| → f u = 0)
    (hg : ContDiff ℝ ∞ g) (hgS : ∀ u, S < |u| → g u = 0) (s t : ℝ) :
    pairAmp (areaInteriorMonopoleOrbit B f s) (areaInteriorMonopoleOrbit B g s) =
      pairAmp (areaInteriorMonopoleOrbit B f t) (areaInteriorMonopoleOrbit B g t) := by
  apply Complex.ext
  · rw [areaMonopoleInteriorLogitGram_re B hf hfR hg hgS s,
      areaMonopoleInteriorLogitGram_re B hf hfR hg hgS t]
  · rw [areaMonopoleInteriorLogitGram_im B hf hfR hg hgS s,
      areaMonopoleInteriorLogitGram_im B hf hfR hg hgS t]

end QG.Scalar.Laboratory
