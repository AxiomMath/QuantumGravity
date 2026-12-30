import QG.Scalar.Measurements.Survey.Apparatus.NativeWriterWork
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Norm and total variation of a translated physical station pulse. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares
open ScalarModel.Stations (envelope)

set_option autoImplicit false

/-- A common constant bounds the profile and the full variation at its own scale. -/
def StationPulseBounds (h : ℝ → ℝ) (σ M : ℝ) : Prop :=
  (∀ t, |h t| ≤ M / σ) ∧ (∫ t, |deriv h t|) ≤ M / σ

private theorem pulse_compact {h : ℝ → ℝ} {σ : ℝ} (hp : pulse h σ) :
    HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hp.2.2.1

theorem stationPulse_deriv_integrable {h : ℝ → ℝ} {σ : ℝ} (hp : pulse h σ) :
    Integrable fun t => |deriv h t| :=
  ((hp.2.1 2).deriv' (n := 1)).continuous.abs.integrable_of_hasCompactSupport
    (pulse_compact hp).deriv.abs

theorem stationEnvelope_eq {c : Constants} {K : Hilbert} {h : ℝ → ℝ} {σ : ℝ}
    (hp : pulse h σ) (L s : ℝ) (G : Op K) :
    envelope c L s σ h G = fun t => (c.hbar / L * h (t / L - s)) • G := by
  funext t
  by_cases ht : |t / L - s| ≤ σ
  · simp [envelope, ht]
  · have hz : h (t / L - s) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => ht (abs_le.mpr (hp.2.2.1 hm))
    simp [envelope, ht, hz]

theorem stationEnvelope_smooth {c : Constants} {K : Hilbert} {h : ℝ → ℝ} {σ : ℝ}
    (hp : pulse h σ) (L s : ℝ) (G : Op K) : ContDiff ℝ 2 (envelope c L s σ h G) := by
  rw [stationEnvelope_eq hp]
  exact (contDiff_const.mul ((hp.2.1 2).comp (by fun_prop))).smul contDiff_const

/-- Translate and dilate the actual envelope. The peak carries one factor of `L⁻¹`. -/
theorem stationEnvelope_peak {c : Constants} {K : Hilbert} {h : ℝ → ℝ} {σ M L R : ℝ}
    (hp : pulse h σ) (hL : 0 < L) (bounds : StationPulseBounds h σ M)
    (s : ℝ) (G : Op K) (hG : ‖G‖ ≤ R) (t : ℝ) :
    ‖envelope c L s σ h G t‖ ≤ R * c.hbar * M / (L * σ) := by
  have hc : 0 ≤ c.hbar / L := div_nonneg c.quantum.le hL.le
  have hM : 0 ≤ M / σ := (abs_nonneg (h t)).trans (bounds.1 t)
  rw [stationEnvelope_eq hp, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ c.hbar / L * (M / σ) * R :=
      mul_le_mul (mul_le_mul_of_nonneg_left (bounds.1 _) hc) hG (norm_nonneg _) (mul_nonneg hc hM)
    _ = _ := by ring

private theorem stationEnvelope_deriv {c : Constants} {K : Hilbert} {h : ℝ → ℝ} {σ L : ℝ}
    (hp : pulse h σ) (s : ℝ) (G : Op K) (t : ℝ) :
    deriv (envelope c L s σ h G) t =
      (c.hbar / L * (deriv h (t / L - s) * (1 / L))) • G := by
  rw [stationEnvelope_eq hp]
  have h := (((hp.2.1 2).differentiable (by norm_num) (t / L - s)).hasDerivAt.comp t
    (((hasDerivAt_id t).div_const L).sub_const s)).const_mul (c.hbar / L)
  exact (h.smul_const G).deriv

/-- The full absolute profile derivative bounds the envelope variation on any
ordered interval, with the same `L⁻¹` scaling as the peak. -/
theorem stationEnvelope_variation {c : Constants} {K : Hilbert} {h : ℝ → ℝ} {σ M L R : ℝ}
    (hp : pulse h σ) (hL : 0 < L) (bounds : StationPulseBounds h σ M)
    (s : ℝ) (G : Op K) (hG : ‖G‖ ≤ R) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ‖deriv (envelope c L s σ h G) t‖) ≤ R * c.hbar * M / (L * σ) := by
  have hc : 0 ≤ c.hbar / L := div_nonneg c.quantum.le hL.le
  have hi : 0 ≤ 1 / L := by positivity
  simp only [stationEnvelope_deriv hp, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
    abs_of_nonneg hi]
  simp_rw [show ∀ t : ℝ, c.hbar / L * (|deriv h (t / L - s)| * (1 / L)) * ‖G‖ =
    (c.hbar / L * (1 / L) * ‖G‖) * |deriv h (t / L - s)| from fun _ => by ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div_sub (f := fun t => |deriv h t|) hL.ne',
    smul_eq_mul]
  have hRange : a / L - s ≤ b / L - s := sub_le_sub_right (div_le_div_of_nonneg_right hab hL.le) s
  have hVariation : (∫ t in a / L - s..b / L - s, |deriv h t|) ≤ M / σ := by
    rw [intervalIntegral.integral_of_le hRange]
    exact (setIntegral_le_integral (stationPulse_deriv_integrable hp)
      (Eventually.of_forall fun _ => abs_nonneg _)).trans bounds.2
  rw [← mul_assoc, show c.hbar / L * (1 / L) * ‖G‖ * L = c.hbar / L * ‖G‖ from by
    field_simp]
  calc
    _ ≤ c.hbar / L * R * (M / σ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hG hc) hVariation
        (intervalIntegral.integral_nonneg hRange (fun _ _ => abs_nonneg _))
        (mul_nonneg hc ((norm_nonneg G).trans hG))
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
