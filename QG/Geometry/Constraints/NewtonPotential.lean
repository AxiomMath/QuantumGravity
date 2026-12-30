import QG.Geometry.Constraints.NewtonRadial
import QG.Geometry.Constraints.NewtonSurface
import QG.Geometry.Constraints.Boundary

/-! Pointwise Newton representation, using the same Euclidean surface
measure as the ADM and momentum fluxes. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Topology
namespace QG.Geometry
open ScalarModel

def newton (f : Function3) (x : Space3) := ∫ y, f y / (4 * Real.pi * ‖x - y‖)

variable {u f : Function3}

private theorem newton_origin (hu : ContDiff ℝ 2 u)
    (hl : Tendsto u (Bornology.cobounded Space3) (𝓝 0)) (hi : Integrable (grad2 u)) :
    Integrable (fun y => grad2 u y / ‖y‖) ∧
      (∫ y, grad2 u y / ‖y‖) = -(4 * Real.pi) * u 0 := by
  have hd (i : Axis) : ContDiff ℝ 1 (partialD u i) := partialD_smooth (m := 1) hu i
  have hc : Continuous (grad2 u) :=
    continuous_finsetSum _ fun i _ => partialD_continuous (hd i) i
  obtain ⟨hw, hr, he⟩ := newton_radial hc hi
  have ha : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, (∫ y in ball 0 r, grad2 u y) / r ^ 2)
      atTop (𝓝 (∫ y, grad2 u y / ‖y‖)) := by
    rw [he]
    exact intervalIntegral_tendsto_integral_Ioi _ hr tendsto_id
  have hb := newton_surface (hu.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) hl
  refine ⟨hw, tendsto_nhds_unique ha (hb.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have he' : (∫ y in ball 0 r, grad2 u y) = surfaceFlux (partialD u) r :=
    divergence_ball hd hi hr.1
  dsimp only
  rw [he', surfaceFlux, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.1.ne')]

theorem newton_representation (hu : ContDiff ℝ 2 u)
    (hl : Tendsto u (Bornology.cobounded Space3) (𝓝 0)) (hi : Integrable f)
    (hp : ∀ x, -grad2 u x = f x) (x : Space3) :
    Integrable (fun y => f y / (4 * Real.pi * ‖x - y‖)) ∧ u x = newton f x := by
  let v := fun y => u (y + x)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_id.add contDiff_const)
  have hl' : Tendsto v (Bornology.cobounded Space3) (𝓝 0) :=
    hl.comp (tendsto_add_const_cobounded x)
  have hd (g : Function3) (i : Axis) :
      partialD (fun y => g (y + x)) i = fun y => partialD g i (y + x) := by
    funext y
    unfold partialD
    rw [fderiv_comp_add_right]
  have hΔ : grad2 v = fun y => -f (y + x) := by
    funext y
    rw [← hp, neg_neg]
    simp only [grad2, v, hd]
  have hi' : Integrable (grad2 v) := by
    rw [hΔ]
    exact (hi.comp_add_right x).neg
  obtain ⟨hw, he⟩ := newton_origin hv hl' hi'
  let g (y : Space3) := f y / (4 * Real.pi * ‖x - y‖)
  have hg : (fun y => g (y + x)) = fun y => -(grad2 v y / ‖y‖) / (4 * Real.pi) := by
    funext y
    simp only [hΔ, neg_div, neg_neg, g]
    rw [show x - (y + x) = -y by abel, norm_neg]
    ring
  have hg' : Integrable (fun y => g (y + x)) := by
    rw [hg]
    exact hw.neg.div_const _
  constructor
  · simpa only [neg_add_cancel_right, add_neg_cancel_right] using hg'.comp_add_right (-x)
  · change u x = ∫ y, g y
    rw [← integral_add_right_eq_self g x, hg, integral_div, integral_neg, he]
    simp only [v, zero_add, neg_mul, neg_neg]
    exact (mul_div_cancel_left₀ _ (by positivity : 4 * Real.pi ≠ 0)).symm

end QG.Geometry
