import QG.Scalar.Scattering.Shifts.HardShiftPhysicalSampling

/-! A column bound for the literal sampling density at the logarithmic jitter
width, using the emission-angle variation on its support. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

/-- The angular integral has mass one at each outgoing energy. The change
in emission angle on the support keeps the energy integral within a
window of width (4|q|/L) around the incoming reference shift. -/
theorem hardShift_soft_column (c : Constants) (v q : Space3) (hq : q ≠ 0)
    (i : Fin 2) (t : ℝ) (n₀ : Angle) (s : Set ℝ) (hs : MeasurableSet s)
    {L : ℝ} (hL : 0 < L)
    (hlog : ∀ e ∈ s, L ≤ 1 + |Real.log (e / c.mass)| ∧
      1 + |Real.log (e / c.mass)| ≤ 2 * L)
    (hosc : ∀ e ∈ s, ∀ n, hardShiftChartDensity c v q i e n t n₀ ≠ 0 →
      |emissionAngle (hardShiftTriple (e, v) q n) i -
        emissionAngle (hardShiftTriple (t, v) q n₀) i| ≤ 1 / L) :
    (∫⁻ e in s, ∫⁻ n, hardShiftChartDensity c v q i e n t n₀ ∂phaseTwo) ≤
      ENNReal.ofReal (hardShiftJitterBound * 8) := by
  let r := ‖q‖
  let ℓ (e : ℝ) := 1 + |Real.log (e / c.mass)|
  let θ (e : ℝ) (n : Angle) := emissionAngle (hardShiftTriple (e, v) q n) i
  let β (e : ℝ) (n : Angle) := e - r * θ e n
  let center := t + r * θ t n₀
  let I := Icc (center - 2 * r / L) (center + 2 * r / L)
  let D := hardShiftJitterBound * (2 * L) / r
  have hr : 0 < r := norm_pos_iff.mpr hq
  have hD : 0 ≤ D := div_nonneg
    (mul_nonneg hardShiftJitterBound_nonneg (by positivity)) hr.le
  have hslope (e : ℝ) : 0 < r / ℓ e := div_pos hr (by dsimp only [ℓ]; positivity)
  have hSupport (e : ℝ) (he : e ∈ s) (n : Angle)
      (hn : hardShiftChartDensity c v q i e n t n₀ ≠ 0) : e ∈ I := by
    have hjitter : |t - β e n| < (r / ℓ e) / 2 := by
      apply lt_of_not_ge
      intro hfar
      have hzero := hardShiftEnergyDensity_eq_zero (hslope e) hfar
      apply hn
      change hardShiftEnergyDensity (β e n) (r / ℓ e) t *
        ENNReal.ofReal (angular (r / e) n.val n₀) = 0
      rw [hzero, zero_mul]
    have hwidth : r / ℓ e ≤ r / L :=
      div_le_div_of_nonneg_left hr.le hL (hlog e he).1
    have hβ : |β e n - t| ≤ r / L := by
      rw [abs_sub_comm]
      linarith only [hjitter, hwidth, div_pos hr hL]
    have hθ : |r * (θ e n - θ t n₀)| ≤ r / L := by
      rw [abs_mul, abs_of_pos hr, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (hosc e he n hn) hr.le
    have hid : e - center = (β e n - t) + r * (θ e n - θ t n₀) := by
      dsimp only [center, β]
      ring
    have hdist : |e - center| ≤ 2 * r / L := by
      rw [hid, two_mul, add_div]
      exact (abs_add_le _ _).trans (add_le_add hβ hθ)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hInner (e : ℝ) (he : e ∈ s) :
      (∫⁻ n, hardShiftChartDensity c v q i e n t n₀ ∂phaseTwo) ≤
        I.indicator (fun _ => ENNReal.ofReal D) e := by
    by_cases hI : e ∈ I
    · rw [indicator_of_mem hI]
      have hDensity (n : Angle) :
          hardShiftEnergyDensity (β e n) (r / ℓ e) t ≤ ENNReal.ofReal D := by
        refine (hardShiftEnergyDensity_le (hslope e)).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlog e he).2 hardShiftJitterBound_nonneg) hr.le
      calc
        _ ≤ ∫⁻ n : Angle, ENNReal.ofReal D * ENNReal.ofReal (angular (r / e) n.val n₀) ∂phaseTwo :=
          lintegral_mono fun n => mul_le_mul_left (hDensity n) _
        _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            hardShift_angular_reverse_lintegral, mul_one]
    · rw [indicator_of_notMem hI]
      have hzero (n : Angle) : hardShiftChartDensity c v q i e n t n₀ = 0 := by
        by_contra hn
        exact hI (hSupport e he n hn)
      simp only [hzero, lintegral_zero, le_rfl]
  calc
    _ ≤ ∫⁻ e in s, I.indicator (fun _ => ENNReal.ofReal D) e :=
      lintegral_mono_ae ((ae_restrict_iff' hs).mpr (ae_of_all _ hInner))
    _ ≤ ∫⁻ e, I.indicator (fun _ => ENNReal.ofReal D) e :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc, ← ENNReal.ofReal_mul hD]
      congr 1
      dsimp only [D, I]
      field_simp [hr.ne', hL.ne']
      ring

end QG.Scalar.Scattering
