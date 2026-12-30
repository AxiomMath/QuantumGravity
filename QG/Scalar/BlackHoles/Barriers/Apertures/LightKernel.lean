import QG.Canonical.BlackHoles.Aperture
import QG.Scalar.BlackHoles.Records.Release.Shell
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Positivity, normalization and support of the smoothed optical source. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel.BH
open QG.Scalar.Records (baseBump_integral_pos)
open scoped Convolution

namespace QG.Scalar.Barriers

private theorem light_baseBump_continuous : Continuous baseBump := by
  have heq (q : ℝ) : baseBump q = expNegInvGlue (1-q^2) := by
    unfold baseBump expNegInvGlue
    by_cases h : q^2 < 1
    · have ha := (sq_lt_one_iff_abs_lt_one q).mp h
      simp [ha, not_le_of_gt (sub_pos.mpr h)]
    · have ha : ¬ |q| < 1 := fun ha => h ((sq_lt_one_iff_abs_lt_one q).mpr ha)
      simp [ha, sub_nonpos.mpr (le_of_not_gt h)]
  rw [funext heq]
  have hc : ContDiff ℝ 0 expNegInvGlue := expNegInvGlue.contDiff
  exact hc.continuous.comp (by fun_prop)

private theorem lightSmooth_zero {d q : ℝ} (hd : 0 < d) (hq : q ∉ Icc (-d) d) : smooth d q = 0 := by
  have h : ¬ |q/d| < 1 := by
    intro hq'
    obtain ⟨hl, hr⟩ := abs_lt.mp hq'
    apply hq
    refine ⟨?_, ?_⟩
    · simpa only [neg_one_mul] using ((lt_div_iff₀ hd).mp hl).le
    · simpa only [one_mul] using ((div_lt_iff₀ hd).mp hr).le
  simp only [smooth, baseBump, ite_eq_right h, zero_div]

theorem lightSmooth_support {d : ℝ} (hd : 0 < d) : tsupport (smooth d) ⊆ Icc (-d) d := by
  apply closure_minimal _ isClosed_Icc
  intro q hq
  by_contra h
  exact (Function.mem_support.mp hq) (lightSmooth_zero hd h)

theorem lightSmooth_continuous (d : ℝ) : Continuous (smooth d) :=
  (light_baseBump_continuous.comp (continuous_id.div_const _)).div_const _

theorem lightSmooth_nonneg {d : ℝ} (hd : 0 < d) (q : ℝ) : 0 ≤ smooth d q := by
  unfold smooth
  refine div_nonneg ?_ (mul_nonneg hd.le baseBump_integral_pos.le)
  unfold baseBump
  split <;> positivity

theorem lightSmooth_integrable {d : ℝ} (hd : 0 < d) : Integrable (smooth d) :=
  (lightSmooth_continuous d).integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure (lightSmooth_support hd))

theorem lightSmooth_mass {d : ℝ} (hd : 0 < d) : (∫ q, smooth d q) = 1 := by
  unfold smooth
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hd, smul_eq_mul,
    div_self (mul_ne_zero hd.ne' baseBump_integral_pos.ne')]

/-- The prescribed causal source with a nonnegative initial pulse and a
nonnegative continuous rate has the full mass and exact containing interval. -/
theorem lightKernel_mass {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 200)) (hpos : ∀ t ∈ Icc 0 200, 0 ≤ w t) :
    let f := fun q => a * smooth (Real.sqrt m) q +
      (∫ v in (0:ℝ)..200*m^2, smooth (Real.sqrt m) (q-v) * w (v/m^2)) / m^2
    (∀ q, 0 ≤ f q) ∧ Integrable f ∧ (∫ q, f q) = a + (∫ t in (0:ℝ)..200, w t) ∧
      tsupport f ⊆ Icc (-Real.sqrt m) (200*m^2 + Real.sqrt m) := by
  let d := Real.sqrt m
  let b := 200*m^2
  let μ := volume.restrict (Ioc 0 b)
  let g := fun v => w (v/m^2)
  let G := g ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] smooth d
  let f := fun q => a * smooth d q + G q / m^2
  have hm₂ : 0 < m^2 := by positivity
  have hd : 0 < d := Real.sqrt_pos.mpr hm
  have hb : 0 ≤ b := by positivity
  have hscaled (v : ℝ) (hv : v ∈ Icc 0 b) : v/m^2 ∈ Icc (0 : ℝ) 200 :=
    ⟨div_nonneg hv.1 hm₂.le, (div_le_iff₀ hm₂).mpr hv.2⟩
  have hgi : Integrable g μ := by
    have hc : ContinuousOn g (Icc 0 b) :=
      hw.comp (continuous_id.div_const _).continuousOn hscaled
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hii := lightSmooth_integrable hd
  have hG : Integrable G :=
    (hgi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hii).integral_prod_left
  have hGdef (q : ℝ) : G q = ∫ v in (0:ℝ)..b, smooth d (q-v) * g v := by
    rw [intervalIntegral.integral_of_le hb]
    unfold G
    simp only [convolution_def, ContinuousLinearMap.mul_apply', mul_comm]
    rfl
  have hmG : (∫ q, G q) = ∫ v, g v ∂μ := by
    simpa only [G, lightSmooth_mass hd, ContinuousLinearMap.mul_apply', mul_one] using
      integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hgi hii
  have hgRescale : (∫ v, g v ∂μ) / m^2 = ∫ t in (0:ℝ)..200, w t := by
    change (∫ v in Ioc 0 b, w (v/m^2)) / m^2 = _
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_comp_div w hm₂.ne',
      zero_div, show b/m^2 = 200 by dsimp only [b]; field_simp,
      smul_eq_mul, mul_div_cancel_left₀ _ hm₂.ne']
  have hf : f = (fun q => a * smooth (Real.sqrt m) q +
      (∫ v in (0:ℝ)..200*m^2, smooth (Real.sqrt m) (q-v) * w (v/m^2)) / m^2) := by
    funext q
    simp only [f, hGdef, d, b, g]
  rw [← hf]
  refine ⟨?_, (hii.const_mul a).add (hG.div_const _), ?_, ?_⟩
  · intro q
    have hGnonneg : 0 ≤ G q := by
      rw [hGdef, intervalIntegral.integral_of_le hb]
      exact setIntegral_nonneg measurableSet_Ioc fun v hv =>
        mul_nonneg (lightSmooth_nonneg hd _) (hpos _ (hscaled v (Ioc_subset_Icc_self hv)))
    exact add_nonneg (mul_nonneg ha (lightSmooth_nonneg hd _)) (div_nonneg hGnonneg hm₂.le)
  · simp only [f]
    rw [integral_add (hii.const_mul a) (hG.div_const _), integral_const_mul, lightSmooth_mass hd,
      mul_one, integral_div, hmG, hgRescale]
  · apply closure_minimal _ isClosed_Icc
    intro q hq
    by_contra hq'
    have hshift (v : ℝ) (hv : v ∈ Icc 0 b) : q-v ∉ Icc (-d) d := by
      intro h
      apply hq'
      exact ⟨by linarith only [h.1, hv.1], by linarith only [h.2, hv.2]⟩
    have hq₀ := hshift 0 ⟨le_rfl, hb⟩
    rw [sub_zero] at hq₀
    have hGzero : G q = 0 := by
      rw [hGdef, intervalIntegral.integral_of_le hb]
      exact setIntegral_eq_zero_of_forall_eq_zero fun v hv => by
        rw [lightSmooth_zero hd (hshift v (Ioc_subset_Icc_self hv)), zero_mul]
    exact (Function.mem_support.mp hq) (by simp only [f, lightSmooth_zero hd hq₀, hGzero,
      mul_zero, zero_div, add_zero])

/-- The same mass and support statement directly on the canonical travel law. -/
theorem aperture_lightSource_mass {F : Barrier} {E : QG.Canonical.Aperture.Family F} {s : Schedule}
    (b : QG.Canonical.Aperture.Travel E s) {e z : ℝ} (hm : 0 < e*(1-z)) (ha : 0 ≤ e*z)
    (hw : ContinuousOn (b.weightedRate e) (Icc 0 200))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 200, 0 ≤ b.weightedRate e t) :
    let m := e*(1-z)
    let f := QG.Canonical.Aperture.lightSource b e z
    (∀ q, 0 ≤ f q) ∧ Integrable f ∧
      (∫ q, f q) = e*z/m + (∫ t in (0:ℝ)..200, b.weightedRate e t) ∧
      tsupport f ⊆ Icc (-Real.sqrt m) (200*m^2 + Real.sqrt m) :=
  lightKernel_mass hm (div_nonneg ha hm.le) hw hpos

end QG.Scalar.Barriers
