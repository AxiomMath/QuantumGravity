import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveClockTransport

/-! Continuity in the whole-line clock Hilbert norm of both physical
first derivatives of a smooth ordinary laboratory path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition

open private postdriveClockProfile_fderiv_continuous from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveClockProfile

variable {R : ℝ} {K : Hilbert}

/-- All first clock derivatives vary continuously in Lebesgue L². Near
each fixed date their supports lie in one compact interval, and the
ordinary first derivatives are uniformly continuous on its product
with the neighboring dates. -/
theorem postdriveClockVectorDerivative_continuous (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (direction : ℝ × ℝ) :
    Continuous (fun s => postdriveClockVectorDerivative ξ hR hv s direction) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  let J := Icc (s - 1) (s + 1)
  let S := Icc (s - 1 - width R) (s + 1 + width R)
  let D (w : ℝ × ℝ) := fderiv ℝ (postdriveClockProfile ξ v) w direction
  let scale := (volume : Measure ℝ).real S ^ (1 / (2 : ℝ≥0∞).toReal)
  let e := ε / (1 + scale)
  have hscale : 0 ≤ scale := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have he : 0 < e := div_pos hε (by linarith)
  have hD : Continuous D := (postdriveClockProfile_fderiv_continuous ξ hv).clm_apply continuous_const
  have hrect : IsCompact (J ×ˢ S) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (hrect.uniformContinuousOn_of_continuous hD.continuousOn) e he
  refine ⟨min 1 η, lt_min zero_lt_one hη, fun t ht => ?_⟩
  have hdist : dist t s < η := ht.trans_le (min_le_right _ _)
  have htJ : t ∈ J := by
    have ha := lt_of_lt_of_le ht (min_le_left _ _)
    rw [Real.dist_eq, abs_lt] at ha
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hzero {r : ℝ} (hr : r ∈ J) {q : ℝ} (hq : q ∉ S) : D (r, q) = 0 := by
    have hq' : q ∉ Icc (r - width R) (r + width R) := by
      rintro ⟨hl, hu⟩
      exact hq ⟨by linarith [hr.1], by linarith [hr.2]⟩
    change fderiv ℝ (postdriveClockProfile ξ v) (r, q) direction = 0
    rw [postdriveClockProfile_fderiv_zero ξ hR v hq', zero_apply]
  have hS : (volume : Measure ℝ) S ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  let W r := postdriveClockVectorDerivative ξ hR hv r direction
  let bound := indicatorConstLp (μ := volume) 2 (isClosed_Icc.measurableSet : MeasurableSet S) hS e
  have hnorm : ‖W t - W s‖ ≤ ‖bound‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (W t) (W s), postdriveClockVectorDerivative_ae ξ hR hv t direction,
      postdriveClockVectorDerivative_ae ξ hR hv s direction,
      (show (bound : ℝ → ℝ) =ᵐ[volume] S.indicator (fun _ => e) from indicatorConstLp_coeFn)]
      with q hsub htq hsq hbq
    rw [hsub, Pi.sub_apply, htq, hsq, hbq]
    change ‖D (t, q) - D (s, q)‖ ≤ ‖S.indicator (fun _ => e) q‖
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq, Real.norm_of_nonneg he.le, ← dist_eq_norm]
      have hh : dist (t, q) (s, q) < η := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdist, by simpa using hη⟩
      exact (hosc _ ⟨htJ, hq⟩ _ ⟨hsJ, hq⟩ hh).le
    · rw [hzero htJ hq, hzero hsJ hq, indicator_of_notMem hq, sub_zero]
      simp only [norm_zero, le_refl]
  have hb : ‖bound‖ ≤ e * scale := by
    simpa only [bound, scale, Real.norm_of_nonneg he.le] using
      (norm_indicatorConstLp_le (c := e) (hμs := hS) (hs := isClosed_Icc.measurableSet) (p := 2))
  have hstrict : e * scale < ε := by
    have hh : 0 < 1 + scale := by linarith
    dsimp only [e]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hh]
    nlinarith only [hε]
  rw [dist_eq_norm]
  exact (hnorm.trans hb).trans_lt hstrict

end QG.Scalar.Records
