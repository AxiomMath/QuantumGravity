import QG.Scalar.Laboratory.Newton.Flow.NewtonInverseDilation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair

/-! The weak estimates for the uncut shear with a dilated test direction. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering
open Geometry.Dirichlet (freeSpace)
open private inverseShear shear from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm shearDifferential_apply trialEinsteinShearWeak_trilinear
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

private theorem shear_square_dilation (c : Constants) {s : ℝ} (hs : 0 < s) (z : E) :
    shear c (newtonPhaseDilation hs z) (newtonPhaseDilation hs z) =
      newtonPhaseDilation hs (shear c z z) := by
  have h := newton_inverse_shear_dilation c hs z
  simpa only [inverseShear, map_sub, sub_right_inj] using h

private theorem shear_polarized_dilation (c : Constants) {s : ℝ} (hs : 0 < s) (z v : E) :
    shear c (newtonPhaseDilation hs z) (newtonPhaseDilation hs v) +
      shear c (newtonPhaseDilation hs v) (newtonPhaseDilation hs z) =
    newtonPhaseDilation hs (shear c z v + shear c v z) := by
  let D := newtonPhaseDilation hs
  have expand (u w : E) : shear c u w + shear c w u =
      shear c (u + w) (u + w) - shear c u u - shear c w w := by
    simp only [map_add, add_apply]
    abel
  rw [expand (D z) (D v), ← map_add D, shear_square_dilation, shear_square_dilation,
    shear_square_dilation, ← map_sub, ← map_sub, ← expand]

/-- The two weak factors and the physical pairing acquire the same
scale factor. The remaining strong norm may be taken on the dilated
test, both in a differentiated slot and in the pairing slot. -/
theorem newton_scaled_shear (c : Constants) :
    ∃ C > 0, ∀ {s : ℝ} (hs : 0 < s) (z p v : E),
      |trialWeakPhasePair p (shear c z v + shear c v z)| ≤
        C * (‖newtonPhaseDilation hs v‖ * weakNorm z * weakNorm p) ∧
      |trialWeakPhasePair v (shear c z z)| ≤
        C * (‖newtonPhaseDilation hs v‖ * weakNorm z ^ 2) := by
  obtain ⟨C, hC, bound⟩ := trialEinsteinShearWeak_trilinear c
  refine ⟨C, hC, ?_⟩
  intro s hs z p v
  let D := newtonPhaseDilation hs
  have cancel {a n u w : ℝ}
      (h : |s * a| ≤ C * (n * (Real.sqrt s * u) * (Real.sqrt s * w))) :
      |a| ≤ C * (n * u * w) := by
    rw [abs_mul, abs_of_pos hs] at h
    apply le_of_mul_le_mul_left _ hs
    calc
      _ ≤ C * (n * (Real.sqrt s * u) * (Real.sqrt s * w)) := h
      _ = Real.sqrt s ^ 2 * (C * (n * u * w)) := by ring
      _ = _ := by rw [Real.sq_sqrt hs.le]
  have hv := (bound (D z) (D v) (D p)).2.1
  rw [shearDifferential_apply, shear_polarized_dilation c hs,
    newtonPhaseDilation_pair hs, newtonPhaseDilation_weakNorm hs,
    newtonPhaseDilation_weakNorm hs] at hv
  refine ⟨cancel hv, ?_⟩
  have hp := (bound (D z) (D z) (D v)).2.2
  rw [shearDifferential_apply, shear_square_dilation c hs, ← map_add,
    newtonPhaseDilation_pair hs, newtonPhaseDilation_weakNorm hs] at hp
  have hDouble := cancel hp
  rw [map_add, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    mul_assoc ‖D v‖, ← pow_two] at hDouble
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)).trans hDouble

end QG.Scalar.Laboratory
