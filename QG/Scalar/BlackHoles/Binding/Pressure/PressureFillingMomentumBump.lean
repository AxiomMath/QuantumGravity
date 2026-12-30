import QG.ScalarModel.Observables
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Volume V, filling a kinetic window. The radial momentum-filter bump has compact support
and a pointwise upper bound on its negative Euclidean Laplacian by a constant times the
bump. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff InnerProductSpace Laplacian
open MeasureTheory

namespace QG.Scalar.Binding.PressureFillingMomentumBump

private def margin (r : ℝ) (x : Space3) : ℝ :=
  1 - r⁻¹ ^ 2 * ‖x‖ ^ 2

/-- The smooth zero extension of the radial exponential, rescaled to radius
`r` about the origin. -/
def momentumBump (r : ℝ) (x : Space3) : ℝ :=
  expNegInvGlue (margin r x)

theorem momentumBump_smooth (r : ℝ) : ContDiff ℝ ∞ (momentumBump r) := by
  have hnorm : ContDiff ℝ ∞ (fun x : Space3 => ‖x‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hm : ContDiff ℝ ∞ (margin r) :=
    contDiff_const.sub (contDiff_const.mul hnorm)
  exact expNegInvGlue.contDiff.comp hm

theorem momentumBump_radial (r : ℝ) {x y : Space3} (h : ‖x‖ = ‖y‖) :
    momentumBump r x = momentumBump r y := by
  simp only [momentumBump, margin, h]

theorem momentumBump_nonneg (r : ℝ) (x : Space3) : 0 ≤ momentumBump r x :=
  expNegInvGlue.nonneg _

private theorem margin_eq (r : ℝ) (x : Space3) :
    margin r x = 1 - (‖x‖ / r) ^ 2 := by
  unfold margin
  rw [div_pow, div_eq_mul_inv, inv_pow, mul_comm (‖x‖ ^ 2)]

private theorem margin_pos_iff {r : ℝ} (hr : 0 < r) (x : Space3) :
    0 < margin r x ↔ ‖x‖ < r := by
  rw [margin_eq, sub_pos, ← one_pow 2, sq_lt_sq₀ (div_nonneg (norm_nonneg _) hr.le)
    zero_le_one, div_lt_one hr]

theorem momentumBump_pos_iff {r : ℝ} (hr : 0 < r) (x : Space3) :
    0 < momentumBump r x ↔ ‖x‖ < r := by
  constructor
  · intro h
    apply (margin_pos_iff hr x).mp
    by_contra! h'
    exact h.ne' (expNegInvGlue.zero_of_nonpos h')
  · intro h
    exact expNegInvGlue.pos_of_pos ((margin_pos_iff hr x).mpr h)

theorem momentumBump_formula {r : ℝ} (hr : 0 < r) (x : Space3) :
    momentumBump r x =
      if ‖x‖ < r then Real.exp (-1 / (1 - (‖x‖ / r) ^ 2)) else 0 := by
  by_cases h : ‖x‖ < r
  · have hm := (margin_pos_iff hr x).mpr h
    simp only [h, ite_true]
    rw [← margin_eq]
    simp only [momentumBump, expNegInvGlue, hm.not_ge, ite_false, neg_div, one_div]
  · simp [h, momentumBump, expNegInvGlue.zero_of_nonpos (not_lt.mp (mt (margin_pos_iff hr x).mp h))]

theorem momentumBump_support {r : ℝ} (hr : 0 < r) :
    Function.support (momentumBump r) = Metric.ball 0 r := by
  ext x
  rw [Function.mem_support, Metric.mem_ball, dist_zero_right, ← momentumBump_pos_iff hr]
  exact ⟨fun h => lt_of_le_of_ne (momentumBump_nonneg r x) h.symm, ne_of_gt⟩

theorem momentumBump_tsupport {r : ℝ} (hr : 0 < r) :
    tsupport (momentumBump r) = Metric.closedBall 0 r := by
  rw [tsupport, momentumBump_support hr, closure_ball _ hr.ne']

theorem momentumBump_hasCompactSupport {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (momentumBump r) := by
  rw [HasCompactSupport, momentumBump_tsupport hr]
  exact isCompact_closedBall _ _

theorem momentumBump_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (momentumBump r) volume :=
  (momentumBump_smooth r).continuous.integrable_of_hasCompactSupport
    (momentumBump_hasCompactSupport hr)

private def glueFirst (t : ℝ) : ℝ :=
  t⁻¹ ^ 2 * expNegInvGlue t

private def glueSecond (t : ℝ) : ℝ :=
  (t⁻¹ ^ 4 - 2 * t⁻¹ ^ 3) * expNegInvGlue t

private theorem hasDerivAt_glue (t : ℝ) : HasDerivAt expNegInvGlue (glueFirst t) t := by
  simpa [glueFirst] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t

private theorem hasDerivAt_glueFirst (t : ℝ) : HasDerivAt glueFirst (glueSecond t) t := by
  convert expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul
    ((Polynomial.X : Polynomial ℝ) ^ 2) t using 1
  · ext u
    simp [glueFirst]
  · simp only [glueSecond, Polynomial.derivative_pow, Polynomial.derivative_X,
      mul_one, Nat.reduceSub, pow_one, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

private theorem hasFDerivAt_margin (r : ℝ) (x : Space3) :
    HasFDerivAt (margin r) ((-(2 * r⁻¹ ^ 2)) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_const (1 : ℝ) x).sub
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (r⁻¹ ^ 2))
  change HasFDerivAt (margin r)
    (0 - r⁻¹ ^ 2 • ((2 : ℕ) • innerSL ℝ x)) x at h
  rw [zero_sub, two_nsmul, ← two_smul ℝ, smul_smul, ← neg_smul] at h
  simpa only [mul_comm (r⁻¹ ^ 2) 2] using h

private theorem bump_deriv (r : ℝ) (x v : Space3) :
    fderiv ℝ (momentumBump r) x v =
      glueFirst (margin r x) * (-(2 * r⁻¹ ^ 2) * ⟪v, x⟫_ℝ) := by
  have h := (hasDerivAt_glue (margin r x)).comp_hasFDerivAt x (hasFDerivAt_margin r x)
  change fderiv ℝ (expNegInvGlue ∘ margin r) x v = _
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm x v]

private theorem bump_second (r : ℝ) (x v : Space3) :
    fderiv ℝ (fderiv ℝ (momentumBump r)) x v v =
      glueSecond (margin r x) * (-(2 * r⁻¹ ^ 2) * ⟪v, x⟫_ℝ) ^ 2 +
        glueFirst (margin r x) * (-(2 * r⁻¹ ^ 2) * ⟪v, v⟫_ℝ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (momentumBump r)) :=
    (momentumBump_smooth r).fderiv_right (by simp)
  have he := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    (hD.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have he' := congrArg (fun L : Space3 →L[ℝ] ℝ => L v) he
  change (fderiv ℝ (fun y => fderiv ℝ (momentumBump r) y v) x) v =
    fderiv ℝ (fderiv ℝ (momentumBump r)) x v v at he'
  rw [← he', show (fun y => fderiv ℝ (momentumBump r) y v) =
    (fun y => glueFirst (margin r y) * (-(2 * r⁻¹ ^ 2) * ⟪v, y⟫_ℝ)) from
      funext fun y => bump_deriv r y v]
  have h₁ := (hasDerivAt_glueFirst (margin r x)).comp_hasFDerivAt x (hasFDerivAt_margin r x)
  have h₂ := (innerSL ℝ v).hasFDerivAt (x := x) |>.const_mul (-(2 * r⁻¹ ^ 2))
  change (fderiv ℝ ((glueFirst ∘ margin r) *
    fun y => -(2 * r⁻¹ ^ 2) * ((innerSL ℝ) v) y) x) v = _
  rw [(h₁.mul h₂).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm x v,
    Function.comp_apply]
  ring

private theorem laplacian_eq_trace (r : ℝ) (x : Space3) :
    Δ (momentumBump r) x =
      4 * r⁻¹ ^ 4 * ‖x‖ ^ 2 * glueSecond (margin r x) -
        6 * r⁻¹ ^ 2 * glueFirst (margin r x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h (i : Fin 3) :
      fderiv ℝ (fderiv ℝ (momentumBump r)) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (4 * r⁻¹ ^ 4 * glueSecond (margin r x)) * (x i) ^ 2 -
        2 * r⁻¹ ^ 2 * glueFirst (margin r x) := by
    rw [bump_second, EuclideanSpace.basisFun_inner, inner_self_eq_norm_sq_to_K,
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one]
    simp
    ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hs : ∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  rw [hs]
  ring

/-- The Laplacian as a polynomial in the inverse radial margin, multiplied
by the bump. The formula holds on the sphere and outside it as well. -/
theorem momentumBump_laplacian (r : ℝ) (x : Space3) :
    let u := (1 - r⁻¹ ^ 2 * ‖x‖ ^ 2)⁻¹
    Δ (momentumBump r) x = r⁻¹ ^ 2 * (4 * u ^ 4 - 12 * u ^ 3 + 2 * u ^ 2) *
      momentumBump r x := by
  let u := (margin r x)⁻¹
  change Δ (momentumBump r) x = r⁻¹ ^ 2 * (4 * u ^ 4 - 12 * u ^ 3 + 2 * u ^ 2) *
    momentumBump r x
  rw [laplacian_eq_trace]
  change 4 * r⁻¹ ^ 4 * ‖x‖ ^ 2 * ((u ^ 4 - 2 * u ^ 3) * momentumBump r x) -
    6 * r⁻¹ ^ 2 * (u ^ 2 * momentumBump r x) = _
  by_cases h : margin r x = 0
  · simp [u, h]
  calc
    _ = r⁻¹ ^ 2 * (4 * (r⁻¹ ^ 2 * ‖x‖ ^ 2) * (u ^ 4 - 2 * u ^ 3) - 6 * u ^ 2) *
        momentumBump r x := by ring
    _ = _ := by
      rw [show r⁻¹ ^ 2 * ‖x‖ ^ 2 = 1 - margin r x by unfold margin; ring]
      congr 2
      dsimp [u]
      field_simp [h]
      ring

private theorem polynomial_bound {u : ℝ} (hu : 0 ≤ u) :
    -(4 * u ^ 4 - 12 * u ^ 3 + 2 * u ^ 2) ≤ 324 := by
  by_cases h₃ : u ≤ 3
  · have hc := pow_le_pow_left₀ hu h₃ 3
    nlinarith only [hc, pow_nonneg hu 4, sq_nonneg u]
  · have h := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h₃)) (pow_nonneg hu 3)
    nlinarith only [h, sq_nonneg u]

/-- The negative Euclidean Laplacian is bounded pointwise by `324/r²`
times the bump. The constant is uniform over the whole space. -/
theorem momentumBump_neg_laplacian_le (r : ℝ) (x : Space3) :
    -(Δ (momentumBump r) x) ≤ (324 * r⁻¹ ^ 2) * momentumBump r x := by
  rw [momentumBump_laplacian]
  let u := (margin r x)⁻¹
  change -(r⁻¹ ^ 2 * (4 * u ^ 4 - 12 * u ^ 3 + 2 * u ^ 2) * momentumBump r x) ≤ _
  by_cases h : 0 < margin r x
  · have hu : 0 ≤ u := inv_nonneg.mpr h.le
    calc
      _ = r⁻¹ ^ 2 * (-(4 * u ^ 4 - 12 * u ^ 3 + 2 * u ^ 2)) * momentumBump r x := by
        ring
      _ ≤ r⁻¹ ^ 2 * 324 * momentumBump r x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (polynomial_bound hu) (sq_nonneg _)) (momentumBump_nonneg r x)
      _ = _ := by ring
  · have hz := expNegInvGlue.zero_of_nonpos (not_lt.mp h)
    simp [momentumBump, hz]

/-- Every fixed open ball about the origin contains the compact support of
such a momentum test. The test is positive at the origin and radial. -/
theorem exists_momentumBump {R : ℝ} (hR : 0 < R) :
    ∃ (ψ : Space3 → ℝ) (C : ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.ball 0 R ∧ 0 < ψ 0 ∧ 0 ≤ C ∧
      (∀ x, 0 ≤ ψ x ∧ -(Δ ψ x) ≤ C * ψ x) ∧
      (∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y) := by
  have hr : 0 < R / 2 := half_pos hR
  refine ⟨momentumBump (R / 2), 324 * (R / 2)⁻¹ ^ 2, momentumBump_smooth _,
    momentumBump_hasCompactSupport hr, ?_, ?_, by positivity,
    fun x => ⟨momentumBump_nonneg _ x, momentumBump_neg_laplacian_le _ x⟩,
    fun _ _ h => momentumBump_radial _ h⟩
  · rw [momentumBump_tsupport hr]
    exact Metric.closedBall_subset_ball (half_lt_self hR)
  · exact (momentumBump_pos_iff hr 0).mpr (by simpa only [norm_zero] using hr)

end QG.Scalar.Binding.PressureFillingMomentumBump
