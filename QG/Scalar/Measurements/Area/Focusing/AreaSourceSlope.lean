import QG.Scalar.Measurements.Area.Focusing.AreaSourceMollifier
import QG.Scalar.Measurements.Area.Focusing.AreaSourceEnvelope

/-! Uniform radial slopes and the quadratic error for the canonical window. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.AreaSource
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private sourceAverage sourceAverage_eq sourceAverage_hasDerivAt sourceAverage_norm_le
  sourceAverage_error from QG.Scalar.Measurements.Area.Focusing.AreaSourceMollifier
open private sourceRadialBudget source_iteratedDeriv_norm_le from QG.Scalar.Measurements.Area.Focusing.AreaSourceEnvelope

variable {I : Band} {Y : Profile} (A : Window I Y)

private theorem areaSource_lo_pos : 0 < A.lo := (sub_pos.mpr I.inside.2).trans A.inside.1

private def areaSlopeConst : ℝ := A.lo⁻¹ + (A.lo^2)⁻¹

private theorem areaSlopeConst_nonneg : 0 ≤ areaSlopeConst A :=
  add_nonneg (inv_nonneg.mpr (areaSource_lo_pos A).le) (inv_nonneg.mpr (sq_nonneg _))

private def unmollifiedSlope (j : ModeIndex) (t : ℝ) : ℝ :=
  deriv (fun r => Y j r/r) t

private theorem norm_slope_quotient_le {t u v M : ℝ}
    (ht : A.lo ≤ t) (hU : ‖u‖ ≤ M) (hV : ‖v‖ ≤ M) :
    ‖u/t - v/t^2‖ ≤ areaSlopeConst A * M := by
  have hp := (areaSource_lo_pos A).trans_le ht
  have hm := (norm_nonneg _).trans hU
  have hpow : A.lo^2 ≤ t^2 := pow_le_pow_left₀ (areaSource_lo_pos A).le ht _
  calc
    _ ≤ ‖u‖ / t + ‖v‖ / t^2 := by
      have h := norm_sub_le (u/t) (v/t^2)
      simpa only [norm_div, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (sq_nonneg t)] using h
    _ ≤ M / A.lo + M / A.lo^2 :=
      add_le_add (div_le_div₀ hm hU (areaSource_lo_pos A) ht)
        (div_le_div₀ hm hV (sq_pos_of_pos (areaSource_lo_pos A)) hpow)
    _ = _ := by unfold areaSlopeConst; simp only [div_eq_mul_inv]; ring

private theorem unmollifiedSlope_eq (hY : smoothList Y I.range) (j : ModeIndex)
    {t : ℝ} (ht : 0 < t) :
    unmollifiedSlope (Y := Y) j t = deriv (Y j) t / t - Y j t / t^2 := by
  have h := (((hY.2.1 j 1).differentiable (by norm_num) t).hasDerivAt).div
    (hasDerivAt_id' t) ht.ne'
  change HasDerivAt (fun r => Y j r/r) _ t at h
  unfold unmollifiedSlope
  rw [h.deriv]
  change (deriv (Y j) t * t - Y j t * 1) / t^2 = _
  field_simp

private theorem areaSourceSlope_estimates (hY : smoothList Y I.range) {δ : ℝ} (hδ : 0 < δ)
    (j : ModeIndex) {t : ℝ} (ht : A.lo ≤ t) :
    let C := areaSlopeConst A
    let M := Real.sqrt (sourceRadialBudget Y j)
    ‖A.slope δ j t‖ ≤ C * M ∧ ‖unmollifiedSlope (Y := Y) j t‖ ≤ C * M ∧
      ‖A.slope δ j t - unmollifiedSlope (Y := Y) j t‖ ≤ C * M * δ^2 := by
  let C := areaSlopeConst A
  let M := Real.sqrt (sourceRadialBudget Y j)
  let f := Y j
  have hF : ContDiff ℝ (2 + 1) f := hY.2.1 j 3
  have hF₀ : ContDiff ℝ 2 f := hY.2.1 j 2
  have hF₁ : ContDiff ℝ 2 (deriv f) := hF.deriv'
  have hB (n : ℕ) (hn : n ≤ 3) (r : ℝ) : ‖iteratedDeriv n f r‖ ≤ M :=
    source_iteratedDeriv_norm_le hY j hn r
  have hb₀ (r : ℝ) : ‖f r‖ ≤ M := by simpa only [iteratedDeriv_zero] using hB 0 (by decide) r
  have hb₁ (r : ℝ) : ‖deriv f r‖ ≤ M := by
    simpa only [iteratedDeriv_one] using hB 1 (by decide) r
  have hb₂ (r : ℝ) : ‖deriv (deriv f) r‖ ≤ M := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 2 (by decide) r
  have hb₃ (r : ℝ) : ‖deriv (deriv (deriv f)) r‖ ≤ M := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 3 (by decide) r
  have hp := (areaSource_lo_pos A).trans_le ht
  have hD : HasDerivAt (sourceAverage A δ f) (sourceAverage A δ (deriv f) t) t :=
    sourceAverage_hasDerivAt A hδ hF₀.continuous hF₁.continuous
      (fun r => ((hF₀.differentiable (by decide)) r).hasDerivAt) hb₁ t
  have hQ : A.slope δ j t =
      sourceAverage A δ (deriv f) t / t - sourceAverage A δ f t / t^2 := by
    have hh := hD.div (hasDerivAt_id' t) hp.ne'
    change HasDerivAt (fun r => sourceAverage A δ f r/r) _ t at hh
    have hEq : (fun r => (∫ u, A.bump δ (r-u) * Y j u)/r) =
        fun r => sourceAverage A δ f r/r := by
      funext r
      rw [sourceAverage_eq]
    unfold Window.slope
    rw [hEq, hh.deriv]
    change (sourceAverage A δ (deriv f) t * t - sourceAverage A δ f t * 1) / t^2 = _
    field_simp
  have h₀ := unmollifiedSlope_eq hY j hp
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ]
    exact norm_slope_quotient_le A ht (sourceAverage_norm_le A hδ hb₁ t)
      (sourceAverage_norm_le A hδ hb₀ t)
  · rw [h₀]
    exact norm_slope_quotient_le A ht (hb₁ t) (hb₀ t)
  · rw [hQ, h₀]
    change ‖(sourceAverage A δ (deriv f) t / t - sourceAverage A δ f t / t^2) -
      (deriv f t / t - f t / t^2)‖ ≤ C * M * δ^2
    rw [show (sourceAverage A δ (deriv f) t / t - sourceAverage A δ f t / t^2) -
      (deriv f t / t - f t / t^2) =
      (sourceAverage A δ (deriv f) t - deriv f t) / t -
        (sourceAverage A δ f t - f t) / t^2 by ring, mul_assoc]
    exact norm_slope_quotient_le A ht (sourceAverage_error A hδ hF₁ hb₃ t)
      (sourceAverage_error A hδ hF₀ hb₂ t)


end QG.Scalar.Laboratory
