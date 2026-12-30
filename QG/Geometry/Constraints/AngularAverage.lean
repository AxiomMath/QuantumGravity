import QG.ScalarModel.ClassicalChart
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Gaussian averaging of the signs of real inner products. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Geometry

open ScalarModel

/-- Each coordinate times the radial Gaussian is Lebesgue integrable. -/
theorem integrable_gaussianCoordinate (i : Axis) :
    Integrable (fun v : Space3 => Real.exp (-‖v‖ ^ 2) * v i) := by
  rw [← (PiLp.volume_preserving_toLp Axis).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Axis → ℝ)).measurableEmbedding]
  let f (j : Axis) (t : ℝ) : ℝ := Real.exp (-(t ^ 2)) * (if j = i then t else 1)
  have hfactor (j : Axis) : Integrable (f j) := by
    by_cases hj : j = i
    · simpa [f, hj, mul_comm] using (integrable_mul_exp_neg_mul_sq zero_lt_one)
    · simpa [f, hj] using (integrable_exp_neg_mul_sq zero_lt_one)
  convert Integrable.fintype_prod (f := f) hfactor using 1
  funext v
  change Real.exp (-‖(WithLp.toLp 2 v : Space3)‖ ^ 2) * v i = ∏ j, f j (v j)
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  dsimp only [f]
  rw [Finset.prod_mul_distrib]
  simp

private def gaussian (v : Space3) : ℝ := Real.exp (-‖v‖ ^ 2)

private def pairingSign (ξ v : Space3) : ℝ := if 0 ≤ ⟪ξ, v⟫_ℝ then 1 else -1

private def signedMoment (ξ a : Space3) : ℝ :=
  ∫ v : Space3, gaussian v * ⟪a, v⟫_ℝ * pairingSign ξ v

private theorem integrable_gaussianInner (a : Space3) :
    Integrable (fun v : Space3 => gaussian v * ⟪a, v⟫_ℝ) := by
  have h (i : Axis) : Integrable (fun v : Space3 => a i * (gaussian v * v i)) :=
    (integrable_gaussianCoordinate i).const_mul (a i)
  convert integrable_finsetSum Finset.univ (fun i _ => h i) using 1
  funext v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem integrable_signedMoment (ξ a : Space3) :
    Integrable (fun v : Space3 => gaussian v * ⟪a, v⟫_ℝ * pairingSign ξ v) := by
  refine (integrable_gaussianInner a).mono ?_ (Filter.Eventually.of_forall fun v => ?_)
  · have h : Measurable (pairingSign ξ) := by
      unfold pairingSign
      exact measurable_const.ite (measurableSet_le measurable_const (by fun_prop))
        measurable_const
    exact (integrable_gaussianInner a).aestronglyMeasurable.mul h.aestronglyMeasurable
  · have h : ‖pairingSign ξ v‖ = 1 := by
      unfold pairingSign
      split <;> simp
    rw [norm_mul, h, mul_one]

private theorem signedMoment_add (ξ a b : Space3) :
    signedMoment ξ (a + b) = signedMoment ξ a + signedMoment ξ b := by
  simp_rw [signedMoment, inner_add_left, mul_add, add_mul]
  exact integral_add (integrable_signedMoment ξ a) (integrable_signedMoment ξ b)

private theorem signedMoment_smul (ξ a : Space3) (t : ℝ) :
    signedMoment ξ (t • a) = t * signedMoment ξ a := by
  unfold signedMoment
  rw [← integral_const_mul]
  congr 1
  funext v
  rw [real_inner_smul_left]
  ring

private theorem signedMoment_isometry (R : Space3 ≃ₗᵢ[ℝ] Space3) (ξ a : Space3) :
    signedMoment (R ξ) (R a) = signedMoment ξ a := by
  unfold signedMoment
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  simp only [gaussian, pairingSign, R.norm_map, R.inner_map_map]

private theorem signedMoment_orthogonal {ξ a : Space3} (h : ⟪ξ, a⟫_ℝ = 0) :
    signedMoment ξ a = 0 := by
  let V : Submodule ℝ Space3 := ℝ ∙ ξ
  let R := V.reflection
  have hξ : R ξ = ξ := V.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self ξ)
  have ha : R a = -a := V.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)
  have heq := signedMoment_isometry R ξ a
  rw [hξ, ha, ← neg_one_smul ℝ a, signedMoment_smul] at heq
  linarith

private def firstAxis : Space3 := EuclideanSpace.single (0 : Axis) (1 : ℝ)

private theorem firstAxis_norm : ‖firstAxis‖ = 1 := by simp [firstAxis]

private theorem firstAxis_inner (a : Space3) : ⟪firstAxis, a⟫_ℝ = a 0 := by
  simp [firstAxis, EuclideanSpace.inner_single_left]

private theorem signedMoment_firstAxis_pos : 0 < signedMoment firstAxis firstAxis := by
  have h (v : Space3) :
      gaussian v * ⟪firstAxis, v⟫_ℝ * pairingSign firstAxis v = gaussian v * |v 0| := by
    rw [pairingSign, firstAxis_inner]
    by_cases hv : 0 ≤ v 0
    · simp [hv, abs_of_nonneg hv]
    · simp [hv, abs_of_neg (lt_of_not_ge hv)]
  unfold signedMoment
  simp_rw [h]
  apply integral_pos_of_integrable_nonneg_nonzero (x := firstAxis)
  · unfold gaussian
    fun_prop
  · exact (integrable_congr (Filter.Eventually.of_forall h)).mp
      (integrable_signedMoment firstAxis firstAxis)
  · intro v
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  · simp [gaussian, firstAxis]

private theorem signedMoment_unit {u : Space3} (hu : ‖u‖ = 1) (a : Space3) :
    signedMoment u a = signedMoment firstAxis firstAxis * ⟪u, a⟫_ℝ := by
  let t : ℝ := ⟪u, a⟫_ℝ
  let b := a - t • u
  have hsplit : a = t • u + b := by dsimp [b]; abel
  have hperp : ⟪u, b⟫_ℝ = 0 := by
    simp [b, inner_sub_right, real_inner_smul_right, hu, t]
  let R := (ℝ ∙ (u - firstAxis))ᗮ.reflection
  have hRu : R u = firstAxis := Submodule.reflection_sub (hu.trans firstAxis_norm.symm)
  have hbase : signedMoment u u = signedMoment firstAxis firstAxis := by
    rw [← signedMoment_isometry R u u, hRu]
  conv_lhs => rw [hsplit]
  rw [signedMoment_add, signedMoment_smul, signedMoment_orthogonal hperp, add_zero, hbase]
  exact mul_comm _ _

/-- One positive constant gives the Gaussian signed moment in every direction and coordinate. -/
theorem exists_pos_gaussianSignIntegral :
    ∃ c : ℝ, 0 < c ∧ ∀ (ξ : Space3) (i : Axis),
      (∫ v : Space3, Real.exp (-‖v‖ ^ 2) * v i * (if 0 ≤ ⟪ξ, v⟫_ℝ then 1 else -1)) =
        c * (ξ i / ‖ξ‖) := by
  refine ⟨signedMoment firstAxis firstAxis, signedMoment_firstAxis_pos, fun ξ i => ?_⟩
  let a : Space3 := EuclideanSpace.single i (1 : ℝ)
  have ha (v : Space3) : ⟪a, v⟫_ℝ = v i := by simp [a, EuclideanSpace.inner_single_left]
  change (∫ v : Space3, gaussian v * v i * pairingSign ξ v) = _
  simp_rw [← ha]
  change signedMoment ξ a = _
  by_cases hξ : ξ = 0
  · rw [hξ, signedMoment_orthogonal (by simp)]
    simp
  · let u : Space3 := ‖ξ‖⁻¹ • ξ
    have hx : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, hx.ne']
    have hsign (v : Space3) : pairingSign ξ v = pairingSign u v := by
      simp [pairingSign, u, real_inner_smul_left, mul_nonneg_iff_of_pos_left (inv_pos.mpr hx)]
    have hm : signedMoment ξ a = signedMoment u a := by
      simp_rw [signedMoment, hsign]
    rw [hm, signedMoment_unit hu, real_inner_comm a u]
    simp [u, real_inner_smul_right, div_eq_inv_mul]

end QG.Geometry
