import QG.Geometry.Constraints.BallDerivatives
import QG.Geometry.Constraints.VanishingFlux
import QG.Geometry.Constraints.FluxLimit

/-! Surface currents with one field of order β and another of order
β−1. The r² area factor leaves a rate uniform in the whole sphere.
Apply the same estimate to all mixed parameter derivatives. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

private def weightedCurrent (F : Axis → BoundedField) (i : Axis) (x : Space3) :=
  weight 10 x * F i x

private theorem normal_integrable (F : Axis → BoundedField) (r : ℝ) :
    Integrable (normalComponent (weightedCurrent F) r) angular := by
  have hc (i : Axis) : Continuous (weightedCurrent F i) :=
    (weightBCF 10).continuous.mul (F i).continuous
  have h : Continuous (normalComponent (weightedCurrent F) r) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (by fun_prop : Continuous (fun n : UnitSphere => n.val i)).mul
      ((hc i).comp (by fun_prop : Continuous (fun n : UnitSphere => r • n.val)))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def sphereForm (r : ℝ) : (Axis → BoundedField) →ₗ[ℝ] ℝ where
  toFun F := surfaceFlux (weightedCurrent F) r
  map_add' F G := by
    have he (n : UnitSphere) : normalComponent (weightedCurrent (F + G)) r n =
        normalComponent (weightedCurrent F) r n + normalComponent (weightedCurrent G) r n := by
      simp only [normalComponent, weightedCurrent, Pi.add_apply, BoundedContinuousFunction.add_apply,
        mul_add, Finset.sum_add_distrib]
    simp only [surfaceFlux, he, integral_add (normal_integrable F r) (normal_integrable G r),
      mul_add]
  map_smul' a F := by
    have he : weightedCurrent (a • F) = a • weightedCurrent F := by
      funext i x
      simp only [weightedCurrent, Pi.smul_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
      ring
    rw [he, surfaceFlux_scale]
    rfl

private def sphereBound (r : ℝ) := (1+r^2) ^ (-(1/4 : ℝ)) * 3 * angular.real Set.univ

private theorem sphereForm_le (r : ℝ) (F : Axis → BoundedField) :
    ‖sphereForm r F‖ ≤ sphereBound r * ‖F‖ := by
  let a := (1 + r^2) ^ (-(1/4 : ℝ))
  change ‖r^2 * ∫ n, normalComponent (weightedCurrent F) r n ∂angular‖ ≤
    a * 3 * angular.real Set.univ * ‖F‖
  rw [← integral_const_mul, mul_right_comm _ (angular.real _)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with n
  have he : a * 3 * ‖F‖ = ∑ _ : Axis, a * ‖F‖ := by simp [Axis]; ring
  rw [he, normalComponent, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : ‖n.val i‖ ≤ 1 := (PiLp.norm_apply_le n.val i).trans (by simp)
  rw [weightedCurrent, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hn)
    (sq_nonneg r)).trans
  rw [← mul_assoc]
  exact mul_le_mul (area_weight r n) (((F i).norm_coe_le_norm _).trans (norm_le_pi_norm F i))
    (norm_nonneg _) (by positivity)

private def sphereTest (r : ℝ) : (Axis → BoundedField) →L[ℝ] ℝ :=
  (sphereForm r).mkContinuous (sphereBound r) (sphereForm_le r)

private theorem sphereTest_bound (r : ℝ) : ‖sphereTest r‖ ≤ sphereBound r :=
  ContinuousLinearMap.opNorm_le_bound _ (by unfold sphereBound; positivity) (sphereForm_le r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → Vector3}

def SurfaceDecay (v : E → Vector3) : Prop := ∀ i, Decay 10 (fun y => v y i)

theorem SurfaceDecay.rate (h : SurfaceDecay v) :
    ∀ᶠ y in 𝓝 0, (∀ r, AnalyticAt ℝ (fun z => surfaceFlux (v z) r) y) ∧
      ∀ n, ∃ K : ℝ, ∀ r, ‖iteratedFDeriv ℝ n (fun z => surfaceFlux (v z) r) y‖ ≤
        (1+r^2) ^ (-(1/4 : ℝ)) * K := by
  choose F ha he using h
  let G := fun y i => F i y
  have hg : AnalyticAt ℝ G 0 := analyticAt_pi_iff.mpr ha
  filter_upwards [hg.eventually_analyticAt, (eventually_all.mpr he).eventually_nhds] with y hy hF
  have heq (r : ℝ) :
      (fun z => surfaceFlux (v z) r) =ᶠ[𝓝 y] sphereTest r ∘ G := by
    filter_upwards [hF] with z hz
    rw [show v z = weightedCurrent (G z) from funext fun i => funext (hz i)]
    rfl
  refine ⟨fun r => (((sphereTest r).analyticAt _).comp hy).congr (heq r).symm, fun n => ?_⟩
  let D := iteratedFDeriv ℝ n G y
  refine ⟨3 * angular.real Set.univ * ‖D‖, fun r => ?_⟩
  rw [((heq r).iteratedFDeriv ℝ n).eq_of_nhds,
    ContinuousLinearMap.iteratedFDeriv_comp_left _ hy.contDiffAt le_rfl]
  apply ((sphereTest r).norm_compContinuousMultilinearMap_le D).trans
  refine (mul_le_mul_of_nonneg_right (sphereTest_bound r) (norm_nonneg D)).trans_eq ?_
  simp only [sphereBound, mul_assoc]

theorem SurfaceDecay.derivatives (h : SurfaceDecay v) :
    AnalyticFlux (fun r y => surfaceFlux (v y) r) (fun _ => 0) := by
  filter_upwards [h.rate] with y hy
  refine ⟨analyticAt_const, fun r _ => hy.1 r, fun n => ?_⟩
  obtain ⟨K, hK⟩ := hy.2 n
  rw [iteratedFDeriv_fun_zero]
  exact squeeze_zero_norm hK (by simpa using
    (radial_decay (p := 1/4) (by norm_num)).mul_const K)

end QG.Geometry
