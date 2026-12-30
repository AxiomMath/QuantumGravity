import QG.Geometry.Constraints.AngularAverage
import QG.Geometry.Constraints.SignMultiplier

/-! Passing an estimate uniform over half spaces to products of Riesz
multipliers. All integrals here are in frequency space and use Lebesgue measure. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

def directionMultiplier (i : Axis) (ξ : Space3) : ℂ := ↑(ξ i / ‖ξ‖)

theorem direction_bound (i : Axis) (ξ : Space3) : ‖directionMultiplier i ξ‖ ≤ 1 := by
  by_cases h : ξ = 0
  · simp [h, directionMultiplier]
  rw [directionMultiplier, Complex.norm_real, norm_div, Real.norm_of_nonneg (norm_nonneg _),
    div_le_one (norm_pos_iff.mpr h)]
  exact PiLp.norm_apply_le ξ i

theorem direction_integrable {f : Space3 → ℂ} (hf : Integrable f) (i : Axis) :
    Integrable (fun ξ => directionMultiplier i ξ * f ξ) := by
  simp_rw [mul_comm (directionMultiplier i _)]
  exact hf.mul_bdd ((show Measurable (directionMultiplier i) by
    unfold directionMultiplier; exact Complex.continuous_ofReal.measurable.comp
      ((by fun_prop : Measurable (fun ξ : Space3 => ξ i)).div (by fun_prop))).aestronglyMeasurable)
    (.of_forall (direction_bound i))

theorem average_direction :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Axis) (f : Space3 → ℂ), Integrable f →
      ∀ M : ℝ, 0 ≤ M →
        (∀ v : Space3, ‖∫ ξ, freqSign v ξ * f ξ‖ ≤ M) →
          ‖∫ ξ, directionMultiplier i ξ * f ξ‖ ≤ C * M := by
  obtain ⟨c, hc, he⟩ := exists_pos_gaussianSignIntegral
  let W (i : Axis) (v : Space3) := Real.exp (-‖v‖^2) * v i
  let A (i : Axis) := ∫ v, ‖W i v‖
  have hA (i : Axis) : 0 ≤ A i := integral_nonneg fun _ => norm_nonneg _
  let K := ∑ i, A i
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ => hA i
  refine ⟨(1+K) / c, by positivity, fun i f hf M hM h => ?_⟩
  have hs : Measurable (fun y : Space3 × Space3 => freqSign y.2 y.1) :=
    measurable_const.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
  have hW : Integrable (fun v => (W i v : ℂ)) :=
    (integrable_gaussianCoordinate i).ofReal
  have hi : Integrable (Function.uncurry (fun ξ v => f ξ * (W i v : ℂ) * freqSign v ξ))
      (volume.prod volume) := by
    refine (hf.mul_prod hW).mul_bdd hs.aestronglyMeasurable (c := 1) (.of_forall fun y => ?_)
    simp
  have hξ (ξ : Space3) :
      (∫ v, f ξ * (W i v : ℂ) * freqSign v ξ) = (c : ℂ) * (directionMultiplier i ξ * f ξ) := by
    have hh := congrArg Complex.ofReal (he ξ i)
    rw [← integral_complex_ofReal] at hh
    simp only [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_neg] at hh
    simp_rw [mul_assoc (f ξ), integral_const_mul]
    unfold W freqSign directionMultiplier
    simp only [Complex.ofReal_mul, hh]
    ring
  have hv (v : Space3) :
      ‖∫ ξ, f ξ * (W i v : ℂ) * freqSign v ξ‖ ≤ ‖W i v‖ * M := by
    simp_rw [show ∀ ξ, f ξ * (W i v : ℂ) * freqSign v ξ = (W i v : ℂ) * (freqSign v ξ * f ξ) from
      fun _ => by ring, integral_const_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)
  have ht := norm_integral_le_of_norm_le ((integrable_gaussianCoordinate i).norm.mul_const M)
    (.of_forall hv)
  rw [← integral_integral_swap hi] at ht
  simp_rw [hξ, integral_const_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc.le, integral_mul_const] at ht
  have hl : A i ≤ 1+K := (Finset.single_le_sum (s := Finset.univ)
    (fun k _ => hA k) (Finset.mem_univ i)).trans (by unfold K; linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  exact ht.trans (mul_le_mul_of_nonneg_right (by simpa only [A, W, norm_mul] using hl) hM)

theorem average_hessian :
    ∃ C : ℝ, 0 < C ∧ ∀ (i j : Axis) (f : Space3 → ℂ), Integrable f →
      ∀ M : ℝ, 0 ≤ M →
        (∀ v w : Space3, ‖∫ ξ, freqSign w ξ *
          (freqSign v ξ * f ξ)‖ ≤ M) →
          ‖∫ ξ, directionMultiplier i ξ * (directionMultiplier j ξ * f ξ)‖ ≤ C * M := by
  obtain ⟨C, hc, h⟩ := average_direction
  refine ⟨C*C, by positivity, fun i j f hf M hM hu => ?_⟩
  rw [mul_assoc]
  apply h i _ (direction_integrable hf j) _ (by positivity)
  intro v
  simp_rw [mul_left_comm (freqSign v _) (directionMultiplier j _)]
  apply h j _ _ _ hM (hu v)
  exact hf.bdd_mul (measurable_freqSign v).aestronglyMeasurable (c := 1) (by simp)

end QG.Geometry
