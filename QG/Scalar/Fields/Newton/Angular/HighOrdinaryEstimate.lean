import QG.Scalar.Fields.Newton.Angular.HighRowAddition
import QG.Scalar.Fields.Newton.Angular.HighWordGradient
import QG.Scalar.Fields.Newton.Angular.HighWordHessian
import QG.Scalar.Fields.Newton.Angular.HighWordRemainder

/-! Pass the ordinary two-edge estimate from the scalar charts to the
physical gradient, its spatial commutator and its two weak variations. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm xNorm_nonneg)
open private weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

theorem high_ordinary_estimate {m : ℕ} (hm : 6 ≤ m) {C : ℝ} (hC : 0 < C) :
    ∃ D > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f → ContDiff ℝ ∞ (newtonGradient f) →
      (∀ b z, f (newtonTranslate b z) = f z) →
      ∀ {y : Amp}, SmoothEnergy y → 0 < xNorm 0 y → ∀ {R : ℝ}, 1 ≤ R →
      xNorm 0 y * R ^ m = xNorm m y → xNorm 2 y ≤ 2 * xNorm 0 y * R ^ 2 →
      HighWordChartJets m (newtonPoint y) f (xNorm 0 y) R C →
      HighRowEstimate m y R D (newtonGradient f) := by
  obtain ⟨K,hK,hGradient⟩ := high_word_gradient hm
  obtain ⟨J,hJ,hRemainder⟩ := high_word_remainder hm
  let D := max C (max (K*C) (J*C))
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D,hC.trans_le hCD,?_⟩
  intro f hp hG hI y hy hd R hR hEq hTwo hChart
  have hWeak : weakNorm (newtonPoint y) = xNorm 0 y := by
    rw [newton_point_eq (hy 2),weakNorm_physical,xNorm_zero_eq_normAmp]
  have hw : weakNorm (newtonPoint y) ≤ 2 * xNorm 0 y := by rw [hWeak]; linarith
  have hx : ‖newtonPoint y‖ ≤ 2 * xNorm 0 y * R ^ 2 := by
    rw [newton_point_eq (hy 2)]
    exact (coordinates_norm_le_xNorm (hy 2)).trans hTwo
  obtain ⟨hLow,hH,hT⟩ := high_word_hessian (by omega : 1 ≤ m) hp hG hd hR hC.le hw hx hChart
  have hPrice : C * xNorm 0 y * R ^ 2 ≤ D * xNorm m y := by
    rw [mul_assoc,← hEq]
    exact mul_le_mul hCD (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (by omega)) hd.le) (by positivity) (hC.le.trans hCD)
  refine ⟨?_,fun v => (hH v).trans (mul_le_mul_of_nonneg_right hPrice (weakNorm_nonneg _)),
    fun u v => (hT u v).trans ?_⟩
  · obtain ⟨g,hg,hgRep⟩ := newton_gradient_smooth_rep hp hG hI hy
    rw [newton_point_eq (hy 2)] at hChart
    refine ⟨g,hg,?_,?_,?_,?_⟩
    · rw [newton_point_eq (hg 2), newton_point_eq (hy 2),hgRep]
    · rw [xNorm_zero_eq_normAmp,← weakNorm_physical (hg 2),hgRep,← newton_point_eq (hy 2)]
      refine hLow.trans ?_
      rw [show C * xNorm 0 y ^ 2 * R ^ 2 = C * xNorm 0 y * R ^ 2 * xNorm 0 y by ring]
      exact mul_le_mul_of_nonneg_right hPrice hd.le
    · refine (hGradient hp hG hI hy hd hR hEq hC.le hChart hg hgRep).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
    intro n hn a
    have hw := smooth_spatialWord hy a
    obtain ⟨l,hl,hlRep⟩ := newton_linearization_smooth_rep hp hG hI hy hw
    refine ⟨l,hl,?_,?_⟩
    · rw [newton_point_eq (hl 2),newton_point_eq (hy 2),newton_point_eq (hw 2)]
      exact hlRep
    · refine (hRemainder hp hG hI hy hd hR hEq hC.le hChart hg hl hgRep hn a hlRep).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD
      (add_nonneg (mul_nonneg (sq_nonneg _) (weakNorm_nonneg _)) (norm_nonneg _)))
        (weakNorm_nonneg _)

end QG.Scalar.Fields
