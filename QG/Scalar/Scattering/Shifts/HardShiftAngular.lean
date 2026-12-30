import QG.Canonical.HardShift
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The specified shift cap has unit mass in both angular directions.
The reverse integral uses the same physical sphere measure and bump. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem shiftAngle_norm (u : Angle) : ‖u.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

theorem hardShift_capIntegral_eq (τ : ℝ) (u v : Angle) :
    (∫ z, capBump τ u.val z ∂phaseTwo) = ∫ z, capBump τ v.val z ∂phaseTwo := by
  let R : Space3 ≃ₗᵢ[ℝ] Space3 := Submodule.reflection (ℝ ∙ (u.val - v.val))ᗮ
  have hR : R u.val = v.val :=
    Submodule.reflection_sub ((shiftAngle_norm u).trans (shiftAngle_norm v).symm)
  have hcap (z : Angle) : capBump τ v.val (angleIsometry R z) = capBump τ u.val z := by
    unfold capBump
    change expNegInvGlue (1 - (1 - ⟪v.val, R z.val⟫_ℝ) / τ^2) =
      expNegInvGlue (1 - (1 - ⟪u.val, z.val⟫_ℝ) / τ^2)
    rw [← hR, R.inner_map_map]
  have hcont : Continuous (capBump τ v.val) := by
    apply (expNegInvGlue.contDiff (n := 0)).continuous.comp
    change Continuous (fun z : Angle => 1 - (1 - ⟪v.val, z.val⟫_ℝ) / τ^2)
    fun_prop
  calc
    _ = ∫ z, capBump τ v.val (angleIsometry R z) ∂phaseTwo := integral_congr_ae (ae_of_all _ fun z => (hcap z).symm)
    _ = _ := by
      have hpres := angleIsometry_measurePreserving R
      rw [← integral_map hpres.measurable.aemeasurable hcont.aestronglyMeasurable, hpres.map_eq]

theorem hardShift_angular_symm (τ : ℝ) (u v : Angle) :
    angular τ u.val v = angular τ v.val u := by
  unfold angular
  rw [hardShift_capIntegral_eq τ u v]
  unfold capBump
  rw [real_inner_comm u.val v.val]

theorem hardShift_angular_column (τ : ℝ) (u : Angle) :
    ∫ v : Angle, angular τ v.val u ∂phaseTwo = 1 := by
  simp_rw [fun v : Angle => hardShift_angular_symm τ v u]
  exact angular_normalized τ u.val (shiftAngle_norm u)

theorem hardShift_jitter_nonneg (b : ℝ) : 0 ≤ jitter b := by
  exact div_nonneg (expNegInvGlue.nonneg _) (integral_nonneg (fun _ => expNegInvGlue.nonneg _))

theorem hardShift_angular_nonneg (τ : ℝ) (v : Space3) (u : Angle) : 0 ≤ angular τ v u :=
  div_nonneg (expNegInvGlue.nonneg _) (integral_nonneg (fun _ => expNegInvGlue.nonneg _))

theorem hardShift_jitter_eq_zero {b : ℝ} (hb : 1/2 ≤ |b|) : jitter b = 0 := by
  have h : (1/2 : ℝ)^2 ≤ b^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (by norm_num) hb _
  simp [jitter, jitterBump, expNegInvGlue.zero_of_nonpos (by linarith : 1 - 4*b^2 ≤ 0)]

theorem hardShift_angular_eq_zero (τ : ℝ) (v : Space3) (u : Angle)
    (hτ : τ ≠ 0) (h : τ^2 ≤ 1 - ⟪v, u.val⟫_ℝ) : angular τ v u = 0 := by
  have h' := (le_div_iff₀ (sq_pos_of_ne_zero hτ)).mpr (by simpa using h : 1 * τ^2 ≤ _)
  simp [angular, capBump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h')]

end QG.Scalar.Scattering
