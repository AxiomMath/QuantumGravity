import QG.Scalar.Geometry.MassVariation.ContinuationMass
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Signed ray radii and the parameter change for physical covariance directions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration

theorem dominatedMassRay_comp_mul {F : ℝ → Space3 → ℝ} (h : DominatedMassRay F)
    {c : ℝ} (hc : 0 < c) : DominatedMassRay (fun t => F (c*t)) := by
  obtain ⟨r, hr, G, hG, hm, hb⟩ := h
  have hmem (t : ℝ) (ht : t ∈ Metric.ball 0 (r/c)) : c*t ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
    rw [abs_mul, abs_of_pos hc]
    exact (lt_div_iff₀' hc).mp ht
  have hd (x : Space3) (t : ℝ) :
      deriv (fun s => F (c*s) x) t = c * deriv (F · x) (c*t) :=
    deriv_comp_mul_left c (F · x) t
  have hdd (x : Space3) (t : ℝ) :
      deriv (deriv (fun s => F (c*s) x)) t = c^2 * deriv (deriv (F · x)) (c*t) := by
    rw [show deriv (fun s => F (c*s) x) = fun s => c * deriv (F · x) (c*s) from funext (hd x)]
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp only [smul_eq_mul, pow_two, mul_assoc]
  refine ⟨r/c, div_pos hr hc, fun x => (c+c^2)*G x, hG.const_mul _, ?_, ?_⟩
  · intro t ht
    simp_rw [hd, hdd]
    exact ⟨((hm _ (hmem _ ht)).1.const_mul _), ((hm _ (hmem _ ht)).2.const_mul _)⟩
  · filter_upwards [hb] with x hx
    refine ⟨hx.1.comp ((contDiff_const.mul contDiff_id).contDiffOn) hmem, ?_⟩
    intro t ht
    have h₀ := (norm_nonneg _).trans (hx.2 (0 : ℝ) (Metric.mem_ball_self hr)).1
    obtain ⟨h₁, h₂⟩ := hx.2 (c*t) (hmem t ht)
    rw [hd, hdd, norm_mul, norm_mul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (sq_nonneg c)]
    exact ⟨(mul_le_mul_of_nonneg_left h₁ hc.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg c)) h₀),
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) h₀)⟩

def covarianceScale (v : Amp) : ℝ := 1 + xNorm 6 (toEnergy units v)

def normalizedCovariance (v : Amp) : Amp := (covarianceScale v)⁻¹ • v

theorem covarianceScale_pos (v : Amp) : 0 < covarianceScale v := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

private theorem toEnergy_real_smul (c : ℝ) (v : Amp) :
    toEnergy units (c • v) = c • toEnergy units v := by
  rw [DifferenceProof.real_smul_amp c v, DifferenceProof.real_smul_amp c (toEnergy units v)]
  funext k j
  simp only [toEnergy, weightedAmp, Pi.smul_apply]
  exact smul_comm _ (c : ℂ) _

theorem normalizedCovariance_smooth {v : Amp} (hv : SmoothEnergy (toEnergy units v)) :
    SmoothEnergy (toEnergy units (normalizedCovariance v)) := by
  unfold normalizedCovariance
  rw [toEnergy_real_smul]
  exact fun n => x_smul _ (hv n)

theorem normalizedCovariance_xNorm {v : Amp} (hv : SmoothEnergy (toEnergy units v)) :
    xNorm 6 (toEnergy units (normalizedCovariance v)) ≤ 1 := by
  unfold normalizedCovariance
  rw [toEnergy_real_smul, xNorm_smul _ (hv 6), abs_of_pos (inv_pos.mpr (covarianceScale_pos v)),
    inv_mul_eq_div, div_le_iff₀ (covarianceScale_pos v), one_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem packet_normalizedCovariance (y v : Amp) (t : ℝ) :
    packet y (normalizedCovariance v) (covarianceScale v * t) = packet y v t := by
  unfold packet normalizedCovariance
  rw [toEnergy_real_smul, smul_smul, mul_comm (covarianceScale v) t, mul_assoc,
    mul_inv_cancel₀ (covarianceScale_pos v).ne', mul_one]

theorem dominatedMassRay_of_normalized {y v : Amp} {solve : Amp → Aux}
    (h : DominatedMassRay (massRayDensity y solve (normalizedCovariance v))) :
    DominatedMassRay (massRayDensity y solve v) := by
  have hs := dominatedMassRay_comp_mul h (covarianceScale_pos v)
  have he : (fun t => massRayDensity y solve (normalizedCovariance v) (covarianceScale v * t)) =
      massRayDensity y solve v := by
    funext t
    simp only [massRayDensity, packet_normalizedCovariance]
  exact he ▸ hs


end QG.Scalar.Geometry.Dirichlet
