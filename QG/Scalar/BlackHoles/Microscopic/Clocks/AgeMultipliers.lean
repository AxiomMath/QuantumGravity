import QG.Scalar.BlackHoles.Microscopic.Clocks.GuardAge

/-! Borel clock multipliers and the quantitative scale margin for the
protected tail, before any draw of contact matrices. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open scoped Topology

namespace QG.Scalar.Microscopic

open QG.Canonical.BH.IdleLaw (Table activated)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}

theorem activated_sine_borel (T : Table B) :
    IsBoundedBorel (fun y : IdleLaw.Setting × ℝ =>
      (Real.sin (activated B T y.1 y.2) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sin.measurable.comp (activated_measurable T)), ⟨1, ?_⟩⟩
  intro y
  simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one _

theorem activated_cosine_borel (T : Table B) :
    IsBoundedBorel (fun y : IdleLaw.Setting × ℝ =>
      (Real.cos (activated B T y.1 y.2) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (Real.continuous_cos.measurable.comp (activated_measurable T)), ⟨1, ?_⟩⟩
  intro y
  simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one _

theorem activated_tail_measurable (T : Table B) :
    MeasurableSet {y : IdleLaw.Setting × ℝ | activated B T y.1 y.2 ≠ 0} :=
  (activated_measurable T (measurableSet_singleton 0)).compl

theorem activated_sine_tail (T : Table B) {H : Hilbert}
    (A : Spectral H (IdleLaw.Setting × ℝ)) (v : H.E) :
    ‖A.bounded (fun y => (Real.sin (activated B T y.1 y.2) : ℂ)) v‖ ≤
      ‖A.P {y | activated B T y.1 y.2 ≠ 0} v‖ := by
  simpa only [one_mul] using spectral_tail_bound A (activated_sine_borel T)
    (activated_tail_measurable T) (fun y h => by
      have he : activated B T y.1 y.2 = 0 := not_not.mp h
      simp [he])
    zero_le_one (fun y => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one _) v

/-- The exact activation tail cannot intersect an age with a cubic margin
that dominates the transition width on the same dyad. -/
theorem protected_age_of_margin (s : IdleLaw.Setting) {R δ u : ℝ}
    (hR : 1 ≤ R) (hr : r s.1 ≤ 4 * R) (hδ : 2 ≤ δ * R ^ 2)
    (hu : u + δ * R ^ 3 < IdleLaw.opens s) :
    u < IdleLaw.opens s - Real.sqrt (r s.1) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hs : Real.sqrt (r s.1) ≤ 2 * R := by
    calc
      Real.sqrt (r s.1) ≤ Real.sqrt (4 * R) := Real.sqrt_le_sqrt hr
      _ = 2 * Real.sqrt R := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]; norm_num
      _ ≤ 2 * R := by
        have h := Real.sq_sqrt hR₀
        have hh : R ≤ R ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (Real.sqrt_nonneg _) hR₀).mp (h.trans_le hh)) (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hδ hR₀
  have hle : Real.sqrt (r s.1) ≤ δ * R ^ 3 := by
    exact hs.trans (by linarith only [hh, show (δ * R ^ 2) * R = δ * R ^ 3 by ring])
  linarith

end QG.Scalar.Microscopic
