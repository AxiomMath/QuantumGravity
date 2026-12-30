import QG.Scalar.Scattering.Clustering.ClusterSphere
import QG.Scalar.Scattering.Radial.RadialNonstationary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Average over displacements in all directions. At each base point
the phase on that sphere may be replaced by a linear phase, with the
error and the reciprocal slope measured in the original variables. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private clusterSphere_constant_eq clusterSphere_cis_continuous
  clusterSphere_cis_norm clusterSphere_cis_add from QG.Scalar.Scattering.Clustering.ClusterSphere
open private hasDerivAt_cis_radial from QG.Scalar.Scattering.Radial.RadialNonstationary

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem late_sphere_linear (w : Space3) :
    ‖∫ a : Angle, cis ⟪w,a.val⟫_ℝ ∂phaseTwo‖ * ‖w‖ ≤ phaseTwo.real univ := by
  by_cases hw : w = 0
  · rw [hw,norm_zero,mul_zero]
    exact measureReal_nonneg
  let z := Complex.I * (‖w‖ : ℂ)
  have hz : ‖z‖ = ‖w‖ := by simp [z]
  let f (x : ℝ) := cis (‖w‖*x)
  have hderiv (x : ℝ) : HasDerivAt f (f x * z) x := by
    simpa only [f,z,id_eq,mul_one] using
      hasDerivAt_cis_radial ((hasDerivAt_id x).const_mul ‖w‖)
  have hc : Continuous (fun x => f x * z) :=
    (clusterSphere_cis_continuous.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1 : ℝ)) (b := 1) (fun x _ => hderiv x) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo] at hFTC
  have h : ‖∫ x in Ioo (-1 : ℝ) 1, f x‖ * ‖w‖ ≤ 2 := by
    rw [← hz,← norm_mul,hFTC]
    exact (norm_sub_le _ _).trans_eq (by simp [f,clusterSphere_cis_norm,one_add_one_eq_two])
  rw [clusterSphere_constant_eq w hw,norm_smul,ENNReal.toReal_ofReal (by positivity),
    Real.norm_of_nonneg (by positivity),mul_assoc,phaseTwo_real_univ_eq]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem late_cis_difference (s t : ℝ) : ‖cis s - cis t‖ ≤ |s-t| := by
  have he : cis s - cis t = (cis (s-t) - 1)*cis t := by
    rw [sub_mul,one_mul,← clusterSphere_cis_add,sub_add_cancel]
  rw [he,norm_mul,clusterSphere_cis_norm,mul_one,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem late_sphere_point {g : Angle → ℂ} (hg : Integrable g phaseTwo)
    {w : Space3} {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ ‖w‖ * B)
    (he : ∀ a : Angle, ‖g a - cis ⟪w,a.val⟫_ℝ * z‖ ≤ B) :
    ‖∫ a, g a ∂phaseTwo‖ ≤ phaseTwo.real univ * (2*B) := by
  have hB : 0 ≤ B := by
    let a : Angle := ⟨axis 0,by simp [axis]⟩
    exact (norm_nonneg _).trans (he a)
  let f (a : Angle) := cis ⟪w,a.val⟫_ℝ
  have hf : Integrable f phaseTwo := by
    have hc : Continuous f := clusterSphere_cis_continuous.comp (by fun_prop)
    exact Integrable.of_bound hc.aestronglyMeasurable 1
      (.of_forall fun a => (clusterSphere_cis_norm _).le)
  have hmain : ‖∫ a, f a * z ∂phaseTwo‖ ≤ phaseTwo.real univ * B := by
    rw [integral_mul_const,norm_mul]
    refine (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (late_sphere_linear w) hB
  have herr := norm_integral_le_of_norm_le_const (μ:=phaseTwo) (.of_forall he)
  rw [integral_sub hg (hf.mul_const _)] at herr
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add herr hmain).trans_eq ?_)
  ring

/-- The integral is independent of the chosen displacement. A different
linearization can be used at each point. On an exceptional set one
may take the linear model to be zero. -/
theorem late_sphere_cancel {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {G : Angle × X → ℂ} {I : ℂ} {B : X → ℝ} (hG : Integrable G (phaseTwo.prod μ))
    (hI : ∀ a, (∫ x, G (a,x) ∂μ) = I) (hB : Integrable B μ)
    (h : ∀ᵐ x ∂μ, ∃ (w : Space3) (z : ℂ), ‖z‖ ≤ ‖w‖ * B x ∧
      ∀ a : Angle, ‖G (a,x) - cis ⟪w,a.val⟫_ℝ * z‖ ≤ B x) :
    ‖I‖ ≤ 2 * ∫ x, B x ∂μ := by
  let V := phaseTwo.real univ
  have hV : 0 < V := by unfold V; rw [phaseTwo_real_univ_eq]; positivity
  have he : (∫ x, ∫ a, G (a,x) ∂phaseTwo ∂μ) = V • I := by
    rw [← integral_prod_symm _ hG,integral_prod _ hG]
    simp only [hI,integral_const,V]
  apply le_of_mul_le_mul_left _ hV
  rw [← Real.norm_of_nonneg hV.le,← norm_smul,← he,Real.norm_of_nonneg hV.le]
  refine (norm_integral_le_of_norm_le ((hB.const_mul 2).const_mul V) ?_).trans_eq ?_
  · filter_upwards [hG.prod_left_ae,h] with x hx hmodel
    obtain ⟨w,z,hz,he'⟩ := hmodel
    exact late_sphere_point hx hz he'
  · rw [integral_const_mul,integral_const_mul]

end QG.Scalar.Scattering
