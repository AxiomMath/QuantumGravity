import QG.Scalar.Measurements.Area.Modular.AreaChiralHalfPlane
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAngularChiral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Topology

/-! Density of compact chiral interval tests in the full radial space. -/

noncomputable section

open Complex Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology ENNReal

namespace QG.Scalar.Laboratory

open private chiralComplex chiralCompactFourier_eq_transform1
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
open private chiralLogitProfile chiralLogit chiralLogit_memLp
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv
open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private areaLogit_interior_image from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleMixedGram
open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
open private laplaceKernel from QG.Scalar.Measurements.Area.Modular.AreaChiralHalfPlane

private def chiralProfileTest {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioo a b) :
    AreaMonopoleLogitTest := by
  let L (r : ℝ) := Real.log ((r - a) / (b - r))
  let R := areaLogitRadius a b 1
  have hL : ContinuousOn L (Ioo a b) := by
    apply ContinuousOn.log
    · exact (continuous_id.sub continuous_const).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn (fun r hr => sub_ne_zero.mpr hr.2.ne')
    · intro r hr
      exact (div_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)).ne'
  have hK : IsCompact (L '' tsupport f) := hc.image_of_continuousOn (hL.mono hs)
  have hR : ContDiff ℝ ∞ R := by
    dsimp [R, areaLogitRadius, areaProjectiveRadius]
    apply ContDiff.div <;> first | fun_prop | (intro y; positivity)
  refine ⟨f ∘ R, ?_, hf.comp hR⟩
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  have hy' : R y ∈ tsupport f := subset_tsupport f hy
  refine ⟨R y, hy', ?_⟩
  simpa only [L, R, areaLogitRadius, one_mul, Real.log_exp] using
    congrArg Real.log (areaProjectiveRadius_coordinate hab (u := Real.exp y) (by positivity))

private theorem chiralProfileTest_pullback {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioo a b) :
    areaInteriorLogitProfile a b (chiralProfileTest hab hf hc hs).1 = f := by
  funext r
  by_cases hr : r ∈ Ioo a b
  · rw [← areaLogit_interior_image hab] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact areaInteriorLogitProfile_pullback hab _ y
  · rw [areaInteriorLogitProfile, ite_eq_right hr]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hr (hs h))).symm

private def chiralRealFourier (f : ℝ → ℝ) (p : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi))⁻¹ • 𝓕 (fun y => (f y : ℂ)) (p / (2 * Real.pi))

private theorem chiralCompact_eq_full {a b : ℝ} {f : ℝ → ℝ}
    (hs : Function.support f ⊆ Icc a b) (p : ℝ) :
    areaEnclosureCompactFourier a b (fun y => (f y : ℂ)) p = chiralRealFourier f p := by
  rw [areaEnclosureCompactFourier, chiralRealFourier, Real.fourier_real_eq_integral_exp_smul,
    ← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Icc a b
  · rw [Set.indicator_of_mem hy]
    congr 2
    have he : -2 * Real.pi * y * (p / (2 * Real.pi)) = -(y * p) := by
      field_simp [Real.pi_ne_zero]
    rw [he, enclosurePhase, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  · have hy' : f y = 0 := notMem_support.mp fun h => hy (hs h)
    simp [Set.indicator_of_notMem, hy, hy']

private theorem chiralRealFourier_translate (f : ℝ → ℝ) (t p : ℝ) :
    chiralRealFourier (fun y => f (y - t)) p =
      Complex.exp (-((p : ℂ) * ((t : ℂ) * I))) * chiralRealFourier f p := by
  simp only [chiralRealFourier, Real.fourier_real_eq_integral_exp_smul, Complex.real_smul]
  rw [mul_left_comm (Complex.exp _) _ _]
  apply congrArg (fun z : ℂ => (↑((Real.sqrt (2 * Real.pi))⁻¹) : ℂ) * z)
  rw [← integral_const_mul, ← integral_add_right_eq_self _ t]
  apply integral_congr_ae
  filter_upwards with y
  rw [add_sub_cancel_right, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

private theorem chiralRealFourier_schwartz {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ v : 𝓢(ℝ, ℂ), (v : ℝ → ℂ) = chiralRealFourier f := by
  let fC : 𝓢(ℝ, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)
  have hp : 0 < 2 * Real.pi := by positivity
  let scale (p : ℝ) := p / (2 * Real.pi)
  have hScale : scale.HasTemperateGrowth := by
    change (fun p : ℝ => p * (2 * Real.pi)⁻¹).HasTemperateGrowth
    fun_prop
  have hLower : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖scale x‖) ^ k := by
    refine ⟨1, 2 * Real.pi, fun x => ?_⟩
    simp only [scale, norm_div, Real.norm_of_nonneg hp.le, pow_one]
    rw [mul_add, mul_one]
    have he : (2 * Real.pi) * (‖x‖ / (2 * Real.pi)) = ‖x‖ := by field_simp
    linarith
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ • SchwartzMap.compCLM ℂ hScale hLower (𝓕 fC), ?_⟩
  ext p
  simp only [smul_apply, chiralRealFourier, SchwartzMap.compCLM_apply,
    comp_apply, scale, SchwartzMap.fourier_coe]
  rfl

private def chiralProfileAmplitude (c : Constants) (f : ℝ → ℝ) (p : ℝ) : ℂ :=
  Real.sqrt (2 * p / c.hbar) • chiralRealFourier f p

private theorem chiralProfileAmplitude_memLp {c : Constants} {f : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (e : ℝ≥0∞) {n : ℕ} (hn : n ≤ 1) :
    MemLp (fun p : ℝ => (p : ℂ)^n * chiralProfileAmplitude c f p) e
      (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨F, hF⟩ := chiralRealFourier_schwartz hs hc
  let W : ℝ → ℂ := fun p => (1 + (p : ℂ)^2)
  have hW : W.HasTemperateGrowth := by dsimp [W]; fun_prop
  let FW := SchwartzMap.smulLeftCLM ℂ W F
  let C := Real.sqrt (2 / c.hbar)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hB : MemLp (fun p => C * ‖FW p‖) e (volume.restrict (Ioi (0 : ℝ))) :=
    ((FW.memLp e).norm.const_mul C).mono_measure Measure.restrict_le_self
  refine hB.mono' ?_ ?_
  · have hContinuous : Continuous (chiralRealFourier f) := hF ▸ F.continuous
    unfold chiralProfileAmplitude
    exact ((continuous_ofReal.pow n).mul
      ((Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).div_const _)).smul
        hContinuous)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hp0 : 0 ≤ p := le_of_lt hp
    have hS : Real.sqrt p ≤ max 1 p := by
      by_cases h : p ≤ 1
      · exact (Real.sqrt_le_one.mpr h).trans (le_max_left _ _)
      · have h' : 1 ≤ p := (lt_of_not_ge h).le
        rw [max_eq_right h']
        apply (Real.sqrt_le_iff).2
        exact ⟨hp0, by nlinarith⟩
    have hPow : p^n * Real.sqrt p ≤ 1 + p^2 := by
      have hnp : n = 0 ∨ n = 1 := by omega
      rcases hnp with rfl | rfl
      · simp only [pow_zero, one_mul]
        refine hS.trans (max_le (le_add_of_nonneg_right (sq_nonneg p)) ?_)
        nlinarith [sq_nonneg (p - 1)]
      · simp only [pow_one]
        exact (mul_le_mul_of_nonneg_left hS hp0).trans (by
          rw [mul_max_of_nonneg _ _ hp0, mul_one, ← pow_two]
          exact max_le (by nlinarith [sq_nonneg (p - 1)]) (le_add_of_nonneg_left zero_le_one))
    have hScale : Real.sqrt (2 * p / c.hbar) = C * Real.sqrt p := by
      rw [show 2 * p / c.hbar = (2 / c.hbar) * p by ring, Real.sqrt_mul (div_nonneg (by norm_num) c.quantum.le : 0 ≤ 2 / c.hbar)]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp0]
    change p^n * ‖Real.sqrt (2 * p / c.hbar) • chiralRealFourier f p‖ ≤ C * ‖FW p‖
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hScale]
    rw [show FW p = W p • F p from SchwartzMap.smulLeftCLM_apply_apply hW F p, norm_smul, hF]
    have hWn : ‖W p‖ = 1 + p^2 := by
      rw [show W p = ((1 + p^2 : ℝ) : ℂ) by simp [W], Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hWn]
    calc
      p ^ n * (C * Real.sqrt p * ‖chiralRealFourier f p‖) =
          C * ((p^n * Real.sqrt p) * ‖chiralRealFourier f p‖) := by ring
      _ ≤ C * ((1 + p^2) * ‖chiralRealFourier f p‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (norm_nonneg _)) hC

private theorem chiralRealFourier_ae_ne_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : support f ⊆ Icc a b)
    (hn : 0 ≤ f) {m : ℝ} (hm : f m ≠ 0) :
    ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))), chiralRealFourier f p ≠ 0 := by
  let F := areaEnclosureCompactFourier a b (fun y => (f y : ℂ))
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hiC := Complex.ofRealCLM.integrable_comp hi
  have h₀ : chiralRealFourier f 0 ≠ 0 := by
    have hpos := integral_pos_of_integrable_nonneg_nonzero hf hi hn hm
    unfold chiralRealFourier
    rw [zero_div, Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    have hi0 : (∫ x : ℝ, Complex.ofReal (f x)) = Complex.ofReal (∫ x : ℝ, f x) :=
      Complex.ofRealCLM.integral_comp_comm hi
    change (Real.sqrt (2 * Real.pi))⁻¹ • (∫ x : ℝ, Complex.ofReal (f x)) ≠ 0
    rw [hi0]
    exact smul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
      (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hA : AnalyticOnNhd ℂ F univ :=
    (areaEnclosureCompactFourier_differentiable hiC.integrableOn).differentiableOn.analyticOnNhd
      isOpen_univ
  have hFn : F 0 ≠ 0 := by
    rw [show F 0 = chiralRealFourier f 0 by simpa using chiralCompact_eq_full hs 0]
    exact h₀
  have hcd := hA.preimage_zero_mem_codiscrete hFn
  have hds : IsDiscrete ({z : ℂ | F z = 0} ∩ univ) :=
    isDiscrete_of_codiscreteWithin (by
      change F ⁻¹' {0}ᶜ ∈ codiscreteWithin univ
      exact hcd)
  have hcF : {z : ℂ | F z = 0}.Countable := by
    have : DiscreteTopology ↑{z : ℂ | F z = 0} := isDiscrete_iff_discreteTopology.mp (by simpa using hds)
    exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have hpre : (Complex.ofReal ⁻¹' {z : ℂ | F z = 0}).Countable :=
    hcF.preimage Complex.ofReal_injective
  have ha : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))), Complex.ofReal p ∉ {z : ℂ | F z = 0} :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (hpre.measure_zero volume))
  filter_upwards [ha] with p hp
  simpa only [mem_ofPred_eq, F, chiralCompact_eq_full hs] using hp

private theorem chiral_test_readout {c : Constants} {I : Band} {f : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hS : tsupport f ⊆ Ioo I.A I.B) :
    (areaEnclosureChiralLogitTest c I (chiralProfileTest (areaOrbit_band I) hs hc hS) :
      ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] chiralProfileAmplitude c f := by
  let F := chiralProfileTest (areaOrbit_band I) hs hc hS
  change ((chiralLogit_memLp c I F).toLp (chiralLogit c I F) : ℝ → ℂ) =ᵐ[_] _
  filter_upwards [(chiralLogit_memLp c I F).coeFn_toLp] with p hp
  rw [hp]
  have he : chiralLogitProfile I F = f :=
    chiralProfileTest_pullback (areaOrbit_band I) hs hc hS
  simp only [chiralLogit, he, areaEnclosureChiral, chiralProfileAmplitude,
    chiralCompact_eq_full ((subset_tsupport f).trans (hS.trans Ioo_subset_Icc_self))]

private theorem chiralProfileAmplitude_translate (c : Constants) (f : ℝ → ℝ) (t p : ℝ) :
    chiralProfileAmplitude c (fun y => f (y - t)) p =
      chiralProfileAmplitude c f p * laplaceKernel p ((t : ℂ) * I) := by
  rw [chiralProfileAmplitude, chiralProfileAmplitude, chiralRealFourier_translate, laplaceKernel,
    Complex.real_smul, Complex.real_smul]
  simp [mul_left_comm, mul_comm]

/-- The full positive radial Lebesgue space is the completed complex
span of the actual compact interval tests. -/
theorem areaEnclosureChiralLogitIsometry_surjective {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {J : Band} (B : FlatInverse e H J) :
    Surjective (areaEnclosureChiralLogitIsometry B) := by
  let S := (Submodule.span ℂ (range (areaEnclosureChiralLogitTest c J))).topologicalClosure
  have hClosed : IsClosed (S : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace S := hClosed.completeSpace_coe
  have hTop : S = ⊤ := by
    apply (Submodule.orthogonal_eq_bot_iff).mp
    refine le_antisymm ?_ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    have hOrth (q : AreaMonopoleLogitTest) : ⟪u, areaEnclosureChiralLogitTest c J q⟫_ℂ = 0 :=
      (S.mem_orthogonal' u).mp hu _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_range_self q)))
    let m := (J.A + J.B) / 2
    let d := (J.B - J.A) / 8
    have hJ := areaOrbit_band J
    have hd : 0 < d := by dsimp [d]; linarith
    let f : ContDiffBump m := ⟨d / 2, d, by positivity, by linarith⟩
    have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
    have hfC : HasCompactSupport (f : ℝ → ℝ) := f.hasCompactSupport
    have hSupport (t : ℝ) (ht : t ∈ Ioo (-d) d) :
        tsupport (fun y => f (y - t)) ⊆ Icc (m - 2*d) (m + 2*d) := by
      apply closure_minimal _ isClosed_Icc
      intro y hy
      have hy' : y - t ∈ tsupport (f : ℝ → ℝ) :=
        subset_tsupport _ (show f (y - t) ≠ 0 from hy)
      rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hy'
      change |y - t - m| ≤ d at hy'
      have hh := abs_le.mp hy'
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIn : Icc (m - 2*d) (m + 2*d) ⊆ Ioo J.A J.B := by
      intro y hy
      have ⟨hl, hr⟩ := hy
      dsimp [m, d] at hl hr
      exact ⟨by linarith, by linarith⟩
    let g (p : ℝ) := conj (u p) * chiralProfileAmplitude c f p
    have huLp : MemLp (fun p => conj (u p)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp u
    have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
      apply (memLp_one_iff_integrable).mp
      exact huLp.fun_mul (by simpa using chiralProfileAmplitude_memLp (c := c) (n := 0) hf hfC 2 (by omega))
    have hgP : IntegrableOn (fun p : ℝ => (p : ℂ) * g p) (Ioi (0 : ℝ)) := by
      apply (memLp_one_iff_integrable).mp
      have hProd : MemLp (fun p : ℝ => conj (u p) * ((p : ℂ)^1 * chiralProfileAmplitude c f p)) 1
          (volume.restrict (Ioi (0 : ℝ))) :=
        huLp.fun_mul (chiralProfileAmplitude_memLp (c := c) hf hfC 2 (by omega : 1 ≤ 1))
      simpa only [g, pow_one, mul_left_comm] using hProd
    have hg₂ : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) :=
      huLp.fun_mul (by simpa using chiralProfileAmplitude_memLp (c := c) (n := 0) hf hfC ⊤ (by omega))
    have hZero (t : ℝ) (ht : t ∈ Ioo (-d) d) : areaChiralLaplace g ((t : ℂ) * I) = 0 := by
      let ft (y : ℝ) := f (y - t)
      have hft : ContDiff ℝ ∞ ft := hf.comp (contDiff_id.sub contDiff_const)
      have hftC : HasCompactSupport ft :=
        isCompact_Icc.of_isClosed_subset isClosed_closure (hSupport t ht)
      have hftS := (hSupport t ht).trans hIn
      have h := hOrth (chiralProfileTest hJ hft hftC hftS)
      rw [L2.inner_def] at h
      rw [← h]
      apply integral_congr_ae
      filter_upwards [chiral_test_readout (c := c) hft hftC hftS] with p hp
      rw [RCLike.inner_apply', hp, chiralProfileAmplitude_translate]
      exact mul_assoc _ _ _
    have hz := areaChiral_positive_unique hg hgP hg₂ (show -d < d by linarith) hZero
    have hfs : support (f : ℝ → ℝ) ⊆ Icc (m - 2*d) (m + 2*d) := by
      simpa only [sub_zero] using (subset_tsupport (fun y => f (y - 0))).trans
        (hSupport 0 ⟨by linarith, hd⟩)
    have hfm : f m ≠ 0 := by
      rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0 ≤ d / 2; positivity))]
      exact one_ne_zero
    have hFn := chiralRealFourier_ae_ne_zero hf.continuous hfC hfs (fun _ => f.nonneg) hfm
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hz, hFn, ae_restrict_mem measurableSet_Ioi] with p hz hFn hp
    have hw : chiralProfileAmplitude c f p ≠ 0 := by
      apply smul_ne_zero _ hFn
      exact (Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hp) c.quantum)).ne'
    have hu0 : conj (u p) = 0 := (mul_eq_zero.mp hz).resolve_right hw
    exact (map_eq_zero_iff _ Complex.conjCLE.injective).mp hu0
  rw [← range_eq_univ, areaEnclosureChiralLogitIsometry_range]
  change (S : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) = univ
  rw [hTop]
  exact Submodule.top_coe

/-- The full angular sum has no residual orthogonal frequency sector. -/
theorem areaEnclosureAngularChiralIsometry_surjective {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {J : Band} (B : FlatInverse e H J)
    (ι : Type*) : Surjective (areaEnclosureAngularChiralIsometry B ι) := by
  intro v
  let E := LinearIsometryEquiv.ofSurjective (areaEnclosureChiralLogitIsometry B)
    (areaEnclosureChiralLogitIsometry_surjective B)
  have hsm := Memℓp.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (lp.memℓp v)
  refine ⟨⟨fun j => E.symm (v j), memℓp_gen ?_⟩, ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using hsm
  · apply lp.ext
    funext j
    rw [areaEnclosureAngularChiralIsometry_apply]
    change E (E.symm (v j)) = v j
    exact E.apply_symm_apply _

end QG.Scalar.Laboratory
