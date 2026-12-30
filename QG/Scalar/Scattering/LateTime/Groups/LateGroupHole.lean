import QG.Scalar.Scattering.LateTime.Groups.LateGroupFold
import QG.Scalar.Scattering.LateTime.Groups.LateRadialPhysical

/-! A truncated log-mass integral on a fixed interval of relative radii.
Its absolute price is logarithmic in the inner radius, uniformly in
the band and in the outer radius. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {ϑ : Cutoff} {δ ρ w K D : ℝ}

def lateGroupHole (ϑ : Cutoff) (δ ρ : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ r in δ..ρ, (ϑ.value r / (Real.pi * r) : ℝ) • (F (-r) - F r)

theorem late_group_hole_support {F : ℝ → ℂ} (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (h : lateGroupHole ϑ δ ρ F ≠ 0) : ∃ r : ℝ, |r| ≤ ρ ∧ F r ≠ 0 := by
  by_contra! hz
  apply h
  rw [lateGroupHole, intervalIntegral.integral_of_le hρ]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  have ha : |r| ≤ ρ := (abs_of_pos (hδ.trans hr.1)).trans_le hr.2
  rw [hz r ha,hz (-r) (by rwa [abs_neg]),sub_self,smul_zero]

theorem late_group_hole_integrable (ϑ : Cutoff) (hδ : 0 < δ) (hρ : δ ≤ ρ)
    {F : ℝ → ℂ} (hf : Continuous F) :
    IntervalIntegrable (fun r => (ϑ.value r / (Real.pi * r) : ℝ) •
      (F (-r) - F r)) volume δ ρ := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hρ]
  exact ((ϑ.smooth 0).continuous.continuousOn.div
    (continuous_const.mul continuous_id).continuousOn
      (fun _ hr => (mul_pos Real.pi_pos (hδ.trans_le hr.1)).ne')).smul
    ((hf.comp continuous_neg).sub hf).continuousOn

theorem late_group_hole_le (hδ : 0 < δ) (hρ : ρ ∈ Icc δ 1) (hK : 0 ≤ K)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K) {F : ℝ → ℂ}
    (hb : ∀ r : ℝ, |r| ≤ ρ → ‖F r‖ ≤ D) :
    ‖lateGroupHole ϑ δ ρ F‖ ≤ 2*K*D*|Real.log δ| := by
  have hD := (norm_nonneg _).trans (hb ρ (abs_of_pos (hδ.trans_le hρ.1)).le)
  have hi : IntegrableOn (fun r : ℝ => 2*K*D*r⁻¹) (Ioc δ ρ) := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun _ hr => (hδ.trans_le hr.1).ne'))
  rw [lateGroupHole,intervalIntegral.integral_of_le hρ.1]
  refine (norm_integral_le_of_norm_le hi (ae_restrict_of_forall_mem measurableSet_Ioc ?_)).trans ?_
  swap
  · rw [integral_const_mul,← intervalIntegral.integral_of_le hρ.1,
      integral_inv_of_pos hδ (hδ.trans_le hρ.1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.log_div (hδ.trans_le hρ.1).ne' hδ.ne']
    linarith only [Real.log_nonpos (hδ.trans_le hρ.1).le hρ.2,neg_le_abs (Real.log δ)]
  intro r hr
  have hr₀ := hδ.trans hr.1
  have hrρ : |r| ≤ ρ := (abs_of_pos hr₀).trans_le hr.2
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcoef : |ϑ.value r / (Real.pi * r)| ≤ K/r := by
    rw [abs_div,abs_of_pos (mul_pos Real.pi_pos hr₀)]
    exact div_le_div₀ hK (hc r ⟨hr₀.le,hr.2.trans hρ.2⟩) hr₀
      (le_mul_of_one_le_left hr₀.le hπ)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul hcoef ((norm_sub_le _ _).trans (add_le_add
    (hb (-r) (by rwa [abs_neg])) (hb r hrρ))) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [div_eq_mul_inv]; ring)

theorem late_group_hole_sub (hδ : 0 < δ) (hρ : ρ ∈ Icc δ 1) (hK : 0 ≤ K)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K) {F G : ℝ → ℂ}
    (hf : Continuous F) (hg : Continuous G) (hb : ∀ r : ℝ, |r| ≤ ρ → ‖F r - G r‖ ≤ D) :
    ‖lateGroupHole ϑ δ ρ F - lateGroupHole ϑ δ ρ G‖ ≤ 2*K*D*|Real.log δ| := by
  have he : lateGroupHole ϑ δ ρ F - lateGroupHole ϑ δ ρ G =
      lateGroupHole ϑ δ ρ (fun r => F r - G r) := by
    unfold lateGroupHole
    rw [← intervalIntegral.integral_sub (late_group_hole_integrable ϑ hδ hρ.1 hf)
      (late_group_hole_integrable ϑ hδ hρ.1 hg)]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [← smul_sub,sub_sub_sub_comm]
  rw [he]
  exact late_group_hole_le hδ hρ hK hc hb

end QG.Scalar.Scattering
