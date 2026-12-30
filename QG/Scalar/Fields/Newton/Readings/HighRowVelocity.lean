import QG.Scalar.Fields.Newton.Angular.HighRowEstimate
import QG.Scalar.Fields.Newton.Angular.HighWordVelocity
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Weak Hessian variation along the spatial axes and the total Hamiltonian flow. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (xNorm_add_le xNorm_eq_of_ae xNorm_nonneg)
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

/-- The interaction gradient bounds apply to the difference between the total
gradient and the base amplitude on the same energy chart. -/
theorem HighRowEstimate.gradient_sub_bounds {m : ℕ} {y g : Amp} {R D : ℝ} {G : E → E}
    (h : HighRowEstimate m y R D G) (hy : SmoothEnergy y) (hg : SmoothEnergy g)
    (hPoint : newtonPoint g = newtonPoint y + G (newtonPoint y)) :
    xNorm 0 (g - y) ≤ D * xNorm m y * xNorm 0 y ∧
      xNorm m (g - y) ≤ D * xNorm m y ^ 2 := by
  obtain ⟨a, ha, haPoint, hLow, hTop, _⟩ := h.1
  have hDiff : X 2 (g - y) := x_sub (hg 2) (hy 2)
  have hEq : newtonPoint (g - y) = newtonPoint a := by
    rw [newton_point_sub (hg 2) (hy 2), hPoint, add_sub_cancel_left, haPoint]
  have hAE : (g - y) =ᵐ[volume] a := by
    apply QG.Canonical.SmallBranch.ae_eq_of_coordinates_eq hDiff (ha 2)
    rw [newton_point_eq hDiff, newton_point_eq (ha 2)] at hEq
    exact congrArg Subtype.val hEq
  simpa only [xNorm_eq_of_ae 0 hAE, xNorm_eq_of_ae m hAE] using And.intro hLow hTop

/-- At the common interpolation scale, both velocities cost at most six times
the top norm in the mixed estimate for the derivative of the Hessian. -/
theorem HighRowEstimate.velocity {m : ℕ} (hm : 6 ≤ m) {y g : Amp} {R D : ℝ} {G : E → E}
    (h : HighRowEstimate m y R D G) (hy : SmoothEnergy y) (hg : SmoothEnergy g)
    (hD : 0 ≤ D) (hPoint : newtonPoint g = newtonPoint y + G (newtonPoint y))
    (hSmall : D * xNorm m y ≤ 1) (hR : 1 ≤ R)
    (hScale : xNorm 0 y * R ^ m = xNorm m y) :
    (∀ j : Axis, ∀ v : E,
      weakNorm (iteratedFDeriv ℝ 2 G (newtonPoint y) ![newtonPoint (spatialAxis j y), v]) ≤
        6 * D * xNorm m y * weakNorm v) ∧
    ∀ v : E,
      weakNorm (iteratedFDeriv ℝ 2 G (newtonPoint y) ![newtonPoint (vectorField g), v]) ≤
        6 * D * xNorm m y * weakNorm v := by
  obtain ⟨hLow, hTop⟩ := h.gradient_sub_bounds hy hg hPoint
  have hSum (i : ℕ) : xNorm i g ≤ xNorm i (g - y) + xNorm i y := by
    simpa only [sub_add_cancel] using xNorm_add_le (x_sub (hg i) (hy i)) (hy i)
  have hgLow : xNorm 0 g ≤ 2 * xNorm 0 y := by
    rw [two_mul]
    exact (hSum 0).trans (add_le_add
      (hLow.trans (mul_le_of_le_one_left (xNorm_nonneg _ _) hSmall)) le_rfl)
  have hgTop : xNorm m g ≤ 2 * xNorm m y := by
    rw [pow_two, ← mul_assoc] at hTop
    rw [two_mul]
    exact (hSum m).trans (add_le_add
      (hTop.trans (mul_le_of_le_one_left (xNorm_nonneg _ _) hSmall)) le_rfl)
  have hAlong (u : E) (hu : R ^ 2 * weakNorm u + ‖u‖ ≤ 6 * xNorm m y) (v : E) :
      weakNorm (iteratedFDeriv ℝ 2 G (newtonPoint y) ![u, v]) ≤
        6 * D * xNorm m y * weakNorm v := calc
    _ ≤ D * (R ^ 2 * weakNorm u + ‖u‖) * weakNorm v := h.2.2 u v
    _ ≤ D * (6 * xNorm m y) * weakNorm v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hD) (weakNorm_nonneg _)
    _ = _ := by ring
  refine ⟨fun j => hAlong _ ?_, hAlong _ ?_⟩
  · exact (high_word_spatial_velocity (by omega : 3 ≤ m) hy hR hScale j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (xNorm_nonneg _ _))
  · simpa only [show (3 : ℝ) * 2 = 6 by norm_num] using
      high_word_vector_velocity (by omega : 3 ≤ m) hg hR hScale (by norm_num) hgLow hgTop

end QG.Scalar.Fields
