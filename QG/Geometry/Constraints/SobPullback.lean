import QG.Geometry.Constraints.FieldSpaces
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Affine pullback on the weighted Sobolev completions of Schwartz functions. -/

noncomputable section

open LineDeriv MeasureTheory SchwartzMap
open scoped ENNReal

namespace QG.Geometry
open ScalarModel

private abbrev linearPullbackTest (T : Space3 ≃L[ℝ] Space3) : Test →L[ℝ] Test :=
  compCLMOfContinuousLinearEquiv ℝ T

private theorem lineDeriv_coordinates (f : Test) (v : Space3) :
    lineDerivOp v f = ∑ j : Axis, v j • testD j f := by
  have hv : ∑ j : Axis, v j • axis j = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
      (EuclideanSpace.basisFun Axis ℝ).sum_repr v
  ext x
  simp only [lineDerivOp_apply_eq_fderiv, _root_.sum_apply, _root_.smul_apply]
  change fderiv ℝ f x v = ∑ j : Axis, v j • fderiv ℝ f x (axis j)
  simp_rw [← map_smul, ← map_sum, hv]

private theorem testD_linearPullback (T : Space3 ≃L[ℝ] Space3) (f : Test) (i : Axis) :
    testD i (linearPullbackTest T f) =
      ∑ j : Axis, (T (axis i)) j • linearPullbackTest T (testD j f) := by
  change lineDerivOp (axis i) (linearPullbackTest T f) = _
  rw [lineDerivOp_compCLMOfContinuousLinearEquiv, lineDeriv_coordinates, map_sum]
  simp only [map_smul]

private theorem bracket_linearPullback_bound (T : Space3 ≃L[ℝ] Space3) (x : Space3) :
    bracket x ≤ max 1 ‖T.symm.toContinuousLinearMap‖ * bracket (T x) := by
  let B := max 1 ‖T.symm.toContinuousLinearMap‖
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hx : ‖x‖ ≤ B * ‖T x‖ := calc
    ‖x‖ = ‖T.symm (T x)‖ := by rw [T.symm_apply_apply]
    _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T x‖ := T.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ B * ‖T x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  change bracket x ≤ B * bracket (T x)
  apply (sq_le_sq₀ (bracket_pos x).le (mul_nonneg hB₀ (bracket_pos _).le)).mp
  rw [mul_pow, bracket_sq, bracket_sq]
  have hx₂ := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [mul_pow] at hx₂
  have hB₂ := pow_le_pow_left₀ zero_le_one hB 2
  rw [one_pow] at hB₂
  nlinarith only [hx₂, hB₂]

private theorem componentNorm_linearPullback (d : ℕ) (T : Space3 ≃L[ℝ] Space3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test,
      componentNorm d (linearPullbackTest T f) ≤ C * componentNorm d f := by
  let B := max 1 ‖T.symm.toContinuousLinearMap‖ ^ d
  let J := ENNReal.ofReal |(LinearMap.det (T.toLinearEquiv : Space3 →ₗ[ℝ] Space3))⁻¹|
  let R := J ^ (1 / (4 : ℝ≥0∞)).toReal
  have hB : 0 ≤ B := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hR : R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hT : MeasurePreserving T volume (J • volume) := by
    refine ⟨T.continuous.measurable, ?_⟩
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  refine ⟨B * R.toReal, mul_nonneg hB ENNReal.toReal_nonneg, fun f => ?_⟩
  let g := fun y : Space3 => bracket y ^ d * f y
  let G := B • (g ∘ T)
  have hg : MemLp g 4 volume := memLp_weighted d f
  have hG : eLpNorm G 4 volume = ‖B‖ₑ * (R * eLpNorm g 4 volume) := by
    change eLpNorm (B • (g ∘ T)) 4 volume = _
    rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving (hg.aestronglyMeasurable.smul_measure J) hT,
      eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top g J hg.aestronglyMeasurable]
    rfl
  have htop : eLpNorm G 4 volume ≠ ∞ := by
    rw [hG]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hR hg.eLpNorm_ne_top)
  have h := eLpNorm_mono (p := 4) (g := G)
    (memLp_weighted d (linearPullbackTest T f)).aestronglyMeasurable fun x => by
      change ‖bracket x ^ d * f (T x)‖ ≤ ‖B • (bracket (T x) ^ d * f (T x))‖
      simp only [norm_mul, norm_pow, norm_smul, Real.norm_of_nonneg hB,
        Real.norm_of_nonneg (bracket_pos _).le]
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (bracket_pos x).le (bracket_linearPullback_bound T x) d) (norm_nonneg _)
  have hreal := ENNReal.toReal_mono htop h
  rw [hG, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hB,
    ← mul_assoc] at hreal
  simpa only [componentNorm_eq, g] using hreal

private theorem includeTest_linearPullback_bound (n d : ℕ) (T : Space3 ≃L[ℝ] Space3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test,
      ‖includeTest n d (linearPullbackTest T f)‖ ≤ C * ‖includeTest n d f‖ := by
  induction n generalizing d with
  | zero =>
    obtain ⟨C, hC, h⟩ := componentNorm_linearPullback d T
    refine ⟨C, hC, fun f => includeTest_norm_le (mul_nonneg hC (norm_nonneg _)) ?_⟩
    intro a ha
    have ha' : a = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
    subst a
    exact (h f).trans (mul_le_mul_of_nonneg_left (component_le_norm 0 d f) hC)
  | succ n ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := componentNorm_linearPullback d T
    obtain ⟨C₁, hC₁, h₁⟩ := ih (d + 1)
    let S := ∑ i : Axis, ∑ j : Axis, ‖(T (axis i)) j‖
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨C₀ + S * C₁, by positivity, fun f =>
      includeTest_norm_le (mul_nonneg (by positivity) (norm_nonneg _)) ?_⟩
    intro a ha
    cases a with
    | nil =>
      exact (h₀ f).trans (mul_le_mul (le_add_of_nonneg_right (mul_nonneg hS hC₁))
        (component_le_norm (n + 1) d f) (componentNorm_nonneg _ _) (by positivity))
    | cons i a =>
      have ha' : a.length ≤ n := Nat.le_of_succ_le_succ ha
      change componentNorm (d + (a.length + 1))
        (testD i (testDerivatives a (linearPullbackTest T f))) ≤ _
      rw [← testD_commutes, testD_linearPullback, ← Nat.add_assoc, Nat.add_right_comm d]
      let A := weightedL4 (d + 1 + a.length) ∘L testDerivatives a
      change ‖A (∑ j : Axis, (T (axis i)) j • linearPullbackTest T (testD j f))‖ ≤ _
      simp only [map_sum, map_smul]
      calc
        _ ≤ ∑ j : Axis, ‖(T (axis i)) j‖ * ‖A (linearPullbackTest T (testD j f))‖ :=
          (norm_sum_le _ _).trans_eq (by simp only [norm_smul])
        _ ≤ ∑ j : Axis, ‖(T (axis i)) j‖ * (C₁ * ‖includeTest (n + 1) d f‖) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (derivative_le_norm n (d + 1) _ ha').trans ((h₁ (testD j f)).trans
            (mul_le_mul_of_nonneg_left (testD_le_norm n d f j) hC₁))
        _ ≤ (C₀ + S * C₁) * ‖includeTest (n + 1) d f‖ := by
          rw [← Finset.sum_mul, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have hi : (∑ j : Axis, ‖(T (axis i)) j‖) ≤ S :=
            Finset.single_le_sum (f := fun k : Axis => ∑ j : Axis, ‖(T (axis k)) j‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
          exact (mul_le_mul_of_nonneg_right hi hC₁).trans (le_add_of_nonneg_left hC₀)

private def sobLinearPullback (n d : ℕ) (T : Space3 ≃L[ℝ] Space3) : Sob n d →L[ℝ] Sob n d :=
  ((includeTest n d ∘L linearPullbackTest T).toLinearMap).extendOfNorm (includeTest n d).toLinearMap

private theorem sobLinearPullback_test (n d : ℕ) (T : Space3 ≃L[ℝ] Space3) (f : Test) :
    sobLinearPullback n d T (includeTest n d f) = includeTest n d (linearPullbackTest T f) := by
  obtain ⟨C, _, h⟩ := includeTest_linearPullback_bound n d T
  exact LinearMap.extendOfNorm_eq (dense_tests n d) ⟨C, h⟩ f

/-- Pull back by the affine map `x ↦ T x + b` on the weighted Sobolev space. -/
def sobPullback (n d : ℕ) (T : Space3 ≃L[ℝ] Space3) (b : Space3) : Sob n d →L[ℝ] Sob n d :=
  sobLinearPullback n d T ∘L sobShift n d b

theorem sobValue_pullback (s d : ℕ) (T : Space3 ≃L[ℝ] Space3) (b : Space3)
    (u : Sob (s + 1) d) (x : Space3) :
    sobValue s d (sobPullback (s + 1) d T b u) x = sobValue s d u (T x + b) := by
  change sobEval s d x (sobPullback (s + 1) d T b u) = sobEval s d (T x + b) u
  refine (dense_tests _ _).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  change sobValue s d (sobLinearPullback (s + 1) d T (sobShift (s + 1) d b
    (includeTest (s + 1) d f))) x = sobValue s d (includeTest (s + 1) d f) (T x + b)
  rw [sobShift_test, sobLinearPullback_test, sobValue_test, sobValue_test]
  exact shiftTest_apply b f (T x)

end QG.Geometry
