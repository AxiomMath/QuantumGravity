import QG.Scalar.Measurements.Stations.QuantumFields.StationHalfFourier
import QG.Scalar.Measurements.Area.Traces.RadialPlancherel
import QG.Scalar.Measurements.Area.Exterior.Fourier

/-! A width-dependent bound on the radial half-order difference form. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Measurements.Stations

open private compact_fourier_deriv from QG.Scalar.Measurements.Area.Traces.RadialPlancherel
open private station_transform_weight_integrable from QG.Scalar.Measurements.Stations.QuantumFields.StationHalfFourier

set_option autoImplicit false

/-- The normalized difference form is bounded by the squared profile and its
first derivative on the radial interval, weighted by the chosen width. -/
theorem stationCellHalf {B w : ℝ} (hb : 0 < B) (hw : 0 < w) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Set.Ioo 0 B) :
    ENNReal.ofReal (1/(2*Real.pi)) *
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((f z.1-f z.2)/(z.1-z.2))^2)) ≤
    ENNReal.ofReal (w⁻¹ * (∫ t in (0:ℝ)..B, (f t)^2) +
      w * ∫ t in (0:ℝ)..B, (deriv f t)^2) := by
  have hCompact : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hs.trans Ioo_subset_Icc_self)
  have hContDeriv : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hInt : Integrable f := hf.continuous.integrable_of_hasCompactSupport hCompact
  have hDerivInt : Integrable (deriv f) :=
    hContDeriv.integrable_of_hasCompactSupport hCompact.deriv
  have hZero (t : ℝ) (ht : t ∉ Ioo 0 B) : f t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => ht (hs hx))
  have hZeroLeft (t : ℝ) (ht : t ≤ 0) : f t = 0 := hZero t (fun hx => (not_lt_of_ge ht) hx.1)
  have hZeroRight (t : ℝ) (ht : B ≤ t) : f t = 0 := hZero t (fun hx => (not_lt_of_ge ht) hx.2)
  let F (ξ : ℝ) := ‖transform1 f ξ‖^2
  let D (ξ : ℝ) := ‖transform1 (deriv f) ξ‖^2
  have hMultiplier (ξ : ℝ) : D ξ = ξ^2 * F ξ := by
    dsimp only [D, F]
    rw [compact_fourier_deriv hb hf.continuous (hf.differentiable (by simp)).differentiableOn
      hInt hZeroLeft hZeroRight hDerivInt]
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
  obtain ⟨hFI, hF⟩ := Area.Exterior.transform1_normSq hInt
    (hf.continuous.memLp_of_hasCompactSupport hCompact)
  obtain ⟨hDI, hD⟩ := Area.Exterior.transform1_normSq hDerivInt
    (hContDeriv.memLp_of_hasCompactSupport hCompact.deriv)
  have hHigh : Integrable (fun ξ => w⁻¹ * F ξ + w * D ξ) :=
    (hFI.const_mul w⁻¹).add (hDI.const_mul w)
  have hLow : IntegrableOn (fun ξ => 2 * (ξ * F ξ)) (Ioi 0) := by
    refine ((station_transform_weight_integrable hf hCompact).const_mul 2).integrableOn.congr_fun
      ?_ measurableSet_Ioi
    intro ξ hξ
    change 2 * (|ξ| * F ξ) = _
    rw [abs_of_pos hξ]
  have hInterval {u : ℝ → ℝ} (hu : tsupport u ⊆ Ioo 0 B) :
      (∫ t, (u t)^2) = ∫ t in (0:ℝ)..B, (u t)^2 := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    rw [Function.support_pow _ (by decide : 2 ≠ 0)]
    exact subset_closure.trans (hu.trans Ioo_subset_Ioc_self)
  rw [stationHalfFourier hf hCompact]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∫ ξ in Ioi (0:ℝ), 2 * (ξ * F ξ) := by rw [integral_const_mul]
    _ ≤ ∫ ξ in Ioi (0:ℝ), w⁻¹ * F ξ + w * D ξ := by
      apply integral_mono hLow hHigh.integrableOn
      intro ξ
      change 2 * (ξ * F ξ) ≤ w⁻¹ * F ξ + w * D ξ
      have hξ : 2 * ξ ≤ w⁻¹ + w * ξ^2 := by
        field_simp [hw.ne']
        nlinarith only [sq_nonneg (w * ξ - 1)]
      rw [hMultiplier]
      calc
        _ = (2 * ξ) * F ξ := by ring
        _ ≤ (w⁻¹ + w * ξ^2) * F ξ := mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
        _ = _ := by ring
    _ ≤ ∫ ξ, w⁻¹ * F ξ + w * D ξ := by
      refine setIntegral_le_integral hHigh (ae_of_all _ fun ξ => ?_)
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr hw.le) (sq_nonneg _))
        (mul_nonneg hw.le (sq_nonneg _))
    _ = _ := by
      rw [integral_add (hFI.const_mul w⁻¹) (hDI.const_mul w), integral_const_mul, integral_const_mul,
        hF, hD, hInterval hs, hInterval (tsupport_deriv_subset.trans hs)]

end QG.Scalar.Measurements.Stations
