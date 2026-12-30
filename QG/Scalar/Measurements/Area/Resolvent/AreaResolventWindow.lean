import QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrated error from replacing both ordinary dual trial columns. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Laboratory

variable {H : Hilbert}

private theorem area_square_norm_le_of_close (u v : H.E) {ε : ℝ}
    (he : ‖u - v‖ ≤ ε) (hv : ‖v‖ ≤ 1) :
    ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 + 2 * ε + ε ^ 2 := by
  have hε := (norm_nonneg _).trans he
  have hu : ‖u‖ ≤ ‖v‖ + ε := by
    calc
      ‖u‖ = ‖(u - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ε := by linarith
  have hsq : ‖u‖ ^ 2 ≤ (‖v‖ + ε) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu _
  nlinarith only [hsq, mul_nonneg hε (sub_nonneg.mpr hv)]

/-- In the upper trial the adjoint column is compared *after* multiplying
by the inverse square root of the resolvent parameter. -/
theorem areaColumnTrial_le_of_close_dual_columns {s ε : ℝ} (hs : 0 < s)
    (b v o a d : H.E) (X C : Op H) (hComm : Commute C.adjoint X)
    (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (h₁ : ‖(b - C o) - a‖ ≤ ε)
    (h₂ : ‖((↑(Real.sqrt s)⁻¹ : ℂ) • C.adjoint v) - d‖ ≤ ε) :
    areaColumnTrial s b v o X ≤ ‖a‖ ^ 2 + ‖d‖ ^ 2 + (4 * ε + 2 * ε ^ 2) := by
  have hn : ‖(↑(Real.sqrt s)⁻¹ : ℂ) • C.adjoint v‖ ^ 2 =
      s⁻¹ * ‖C.adjoint v‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt hs.le]
  have hh₁ := area_square_norm_le_of_close _ a h₁ ha
  have hh₂ := area_square_norm_le_of_close _ d h₂ hd
  rw [hn] at hh₂
  linarith [areaColumnTrial_dual_le hs b v o X C hComm]

private theorem area_lintegral_const_div {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : 0 ≤ K) :
    (∫⁻ s in Ioc a b, ENNReal.ofReal (K / s)) =
      ENNReal.ofReal (K * Real.log (b / a)) := by
  have hc : ContinuousOn (fun s : ℝ => K / s) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun s hs => (ha.trans_le hs.1).ne')
  have hI : IntervalIntegrable (fun s : ℝ => K / s) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  have hn : ∀ᵐ s ∂(volume.restrict (Ioc a b)), 0 ≤ K / s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => div_nonneg hK (ha.trans hs.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1 hn, ← intervalIntegral.integral_of_le hab]
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans_le hab), ← div_eq_mul_inv]

/-- The two norm comparisons incur a single logarithmic-window error.
The bounded physical trial may depend arbitrarily on the parameter. -/
theorem areaColumnTrial_window_le_of_close_dual_columns {a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hε : 0 ≤ ε)
    (v o : H.E) (A D : ℝ → H.E) (X C : ℝ → Op H)
    (hComm : ∀ s ∈ Ioc a b, Commute (C s).adjoint (X s))
    (hA : ∀ s ∈ Ioc a b, ‖A s‖ ≤ 1) (hD : ∀ s ∈ Ioc a b, ‖D s‖ ≤ 1)
    (h₁ : ∀ s ∈ Ioc a b, ‖(v - C s o) - A s‖ ≤ ε)
    (h₂ : ∀ s ∈ Ioc a b, ‖((↑(Real.sqrt s)⁻¹ : ℂ) • (C s).adjoint v) - D s‖ ≤ ε) :
    (∫⁻ s in Ioc a b, ENNReal.ofReal ((areaColumnTrial s v v o (X s) - (1+s)⁻¹) / s)) ≤
      (∫⁻ s in Ioc a b, ENNReal.ofReal ((‖A s‖ ^ 2 + ‖D s‖ ^ 2 - (1+s)⁻¹) / s)) +
        ENNReal.ofReal ((4 * ε + 2 * ε ^ 2) * Real.log (b / a)) := by
  let K : ℝ := 4 * ε + 2 * ε ^ 2
  let δ (s : ℝ) := ENNReal.ofReal (K / s)
  let F (s : ℝ) := ENNReal.ofReal ((‖A s‖ ^ 2 + ‖D s‖ ^ 2 - (1+s)⁻¹) / s)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [← area_lintegral_const_div ha hab hK]
  change _ ≤ (∫⁻ s in Ioc a b, F s) + (∫⁻ s in Ioc a b, δ s)
  rw [← lintegral_add_right F (show Measurable δ by dsimp [δ]; fun_prop)]
  refine lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun s hs => ?_)
  have hp : 0 < s := ha.trans hs.1
  have h := areaColumnTrial_le_of_close_dual_columns hp v v o (A s) (D s) (X s) (C s)
    (hComm s hs) (hA s hs) (hD s hs) (h₁ s hs) (h₂ s hs)
  change _ ≤ ENNReal.ofReal ((‖A s‖ ^ 2 + ‖D s‖ ^ 2 - (1+s)⁻¹) / s) +
    ENNReal.ofReal (K / s)
  apply le_trans _ ENNReal.ofReal_add_le
  rw [← add_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff_of_pos_right hp).2
  dsimp [K]
  linarith

end QG.Scalar.Laboratory
