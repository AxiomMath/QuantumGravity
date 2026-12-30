import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Periodic integration for the angular primitive and the mean forcing. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Average over one full angular period based at zero. -/
def carrierPhaseMean (P : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ θ in 0..P, f θ) / P

/-- Integration over a complete period controls the zero-mean part by
the angular derivative bound, uniformly in the base phase. -/
theorem abs_sub_carrierPhaseMean_le {P M : ℝ} (hP : 0 < P) (hM : 0 ≤ M)
    {f df : ℝ → ℝ} (hper : Function.Periodic f P)
    (hd : ∀ θ, HasDerivAt f (df θ) θ) (hb : ∀ θ, |df θ| ≤ M) (θ : ℝ) :
    |f θ - carrierPhaseMean P f| ≤ M * P := by
  have hle : θ ≤ θ + P := le_add_of_nonneg_right hP.le
  have hstep : ∀ φ ∈ Icc θ (θ + P), |f θ - f φ| ≤ M * P := by
    intro φ hφ
    have hdif := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => by simpa [Real.norm_eq_abs] using hb t) φ hφ
    rw [Real.norm_eq_abs, abs_sub_comm] at hdif
    exact hdif.trans (mul_le_mul_of_nonneg_left (by linarith only [hφ.2]) hM)
  have hJ : ‖∫ φ in θ..θ+P, f θ - f φ‖ ≤ (M * P) * P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := θ) (b := θ + P) (C := M * P) (f := fun φ => f θ - f φ) (by
        intro φ hφ
        rw [uIoc_of_le hle] at hφ
        simpa [Real.norm_eq_abs] using hstep φ ⟨hφ.1.le, hφ.2⟩)
    simpa only [add_sub_cancel_left, abs_of_pos hP] using h
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    hper.intervalIntegral_add_eq θ 0, zero_add, Real.norm_eq_abs] at hJ
  have he : f θ * P - (∫ φ in 0..P, f φ) = (f θ - carrierPhaseMean P f) * P := by
    unfold carrierPhaseMean
    field_simp
  rw [mul_comm P (f θ), he, abs_mul, abs_of_pos hP] at hJ
  exact le_of_mul_le_mul_right hJ hP

/-- The relation `Q ∂θu = G₃ - ∂₃u` yields the longitudinal gain
for the oscillatory configuration at every phase. -/
theorem abs_sub_carrierPhaseMean_le_of_longitudinal {P Q G X : ℝ} (hP : 0 < P)
    (hQ : Q ≠ 0) (hG : 0 ≤ G) (hX : 0 ≤ X) {f df g dx : ℝ → ℝ}
    (hper : Function.Periodic f P) (hd : ∀ θ, HasDerivAt f (df θ) θ)
    (hcompat : ∀ θ, Q * df θ = g θ - dx θ)
    (hg : ∀ θ, |g θ| ≤ G) (hx : ∀ θ, |dx θ| ≤ X) (θ : ℝ) :
    |f θ - carrierPhaseMean P f| ≤ (G + X) / |Q| * P := by
  apply abs_sub_carrierPhaseMean_le hP (by positivity) hper hd _ θ
  intro φ
  apply (le_div_iff₀ (abs_pos.mpr hQ)).2
  rw [mul_comm, ← abs_mul, hcompat]
  exact (abs_sub _ _).trans (add_le_add (hg φ) (hx φ))

/-- The carrier derivative in the mean interaction can be put on the
coefficient, because the two boundary values cancel over one period. -/
theorem carrierPhaseMean_mul_deriv (P Q : ℝ) {f df g dg : ℝ → ℝ}
    (hperF : Function.Periodic f P) (hperG : Function.Periodic g P)
    (hf : ∀ θ, HasDerivAt f (df θ) θ) (hg : ∀ θ, HasDerivAt g (dg θ) θ)
    (hdf : IntervalIntegrable df volume 0 P) (hdg : IntervalIntegrable dg volume 0 P) :
    carrierPhaseMean P (fun θ => f θ * (Q * dg θ)) =
      -carrierPhaseMean P (fun θ => (Q * df θ) * g θ) := by
  have hpF : f P = f 0 := by simpa only [zero_add] using hperF 0
  have hpG : g P = g 0 := by simpa only [zero_add] using hperG 0
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => hf t) (fun t _ => hg t) hdf hdg
  rw [hpF, hpG, sub_self, zero_sub] at h
  unfold carrierPhaseMean
  simp_rw [show ∀ θ, f θ * (Q * dg θ) = Q * (f θ * dg θ) by intro; ring,
    mul_assoc, intervalIntegral.integral_const_mul, h]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
