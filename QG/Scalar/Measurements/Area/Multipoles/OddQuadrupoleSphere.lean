import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngular
import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial

/-! Whole-solid-angle contraction of the odd quadrupole in momentum
coordinates. The zonal integration uses the canonical sphere moments. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private screenMatrix angularPoint axialOddHessian from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngular
open private skyMap skyEquiv skyEquiv_preserving from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private plane plane_continuous phaseSlope sphereMoment sphereMoment_hasDeriv
  radialPlane radialPlaneD radialPlane_hasDeriv radialPlaneD_hasDeriv from QG.Scalar.Measurements.Area.Modular.AreaFlux

private def axialUnit : Space3 := angularPoint 0 0 1

private def quarterAboutThirdCoord (n : Space3) : Space3 :=
  angularPoint (-n 1) (n 0) (n 2)

private def quarterAboutThird : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun := quarterAboutThirdCoord
  invFun n := angularPoint (n 1) (-n 0) (n 2)
  left_inv n := by ext i; fin_cases i <;> simp [quarterAboutThirdCoord, angularPoint]
  right_inv n := by ext i; fin_cases i <;> simp [quarterAboutThirdCoord, angularPoint]
  map_add' n m := by ext i; fin_cases i <;> simp [quarterAboutThirdCoord, angularPoint, add_comm]
  map_smul' a n := by ext i; fin_cases i <;> simp [quarterAboutThirdCoord, angularPoint]
  norm_map' n := by
    change ‖quarterAboutThirdCoord n‖ = ‖n‖
    have h : ‖quarterAboutThirdCoord n‖^2 = ‖n‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [quarterAboutThirdCoord, angularPoint]
      ring
    nlinarith [norm_nonneg n, norm_nonneg (quarterAboutThirdCoord n)]

private theorem axialInner (ρ : ℝ) (n : Space3) :
    ⟪ρ • axialUnit, n⟫_ℝ = ρ * n 2 := by
  rw [real_inner_smul_left]
  simp [axialUnit, angularPoint, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_three]

private def axialOddProjection (Q : Mat3) (p q ρ r : ℝ) : ℂ :=
  ∫ n : Angle, (oddQuadrupoleMixedEntry Q p q (n.val 0) (n.val 1) (n.val 2) : ℂ) *
    plane (ρ • axialUnit) (r • n.val) ∂solid

private def oddZonalPlane (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, ((⟪k,n.val⟫_ℝ / ‖k‖) * (1 - (⟪k,n.val⟫_ℝ / ‖k‖)^2) : ℝ) *
    plane k (r • n.val) ∂solid

private theorem axialUnit_norm : ‖axialUnit‖ = 1 := by
  have h : ‖axialUnit‖^2 = 1 := by
    norm_num [axialUnit, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, angularPoint]
  nlinarith [norm_nonneg axialUnit]

/-- The integration uses invariant solid angle on the whole sphere. The
quarter-turn average fixes the Frobenius screen contraction. -/
theorem axialOddProjection_eq (Q : Mat3) (hQ : Q.IsSymm) (p q ρ r : ℝ) (hρ : 0 < ρ) :
    axialOddProjection Q p q ρ r =
      -(dot3 (screenMatrix p q) (axialOddHessian Q) : ℂ) / 2 *
        oddZonalPlane (ρ • axialUnit) r := by
  let S := quarterAboutThird
  let k := ρ • axialUnit
  let F (n : Angle) : ℂ :=
    (oddQuadrupoleMixedEntry Q p q (n.val 0) (n.val 1) (n.val 2) : ℂ) *
      plane k (r • n.val)
  let F₁ (n : Angle) := F (skyMap S n)
  let F₂ (n : Angle) := F₁ (skyMap S n)
  let F₃ (n : Angle) := F₂ (skyMap S n)
  let G (n : Angle) : ℂ :=
    ((n.val 2) * (1 - (n.val 2)^2) : ℝ) * plane k (r • n.val)
  let C := dot3 (screenMatrix p q) (axialOddHessian Q)
  have hc₀ (n : Space3) : S n 0 = -(n 1) := rfl
  have hc₁ (n : Space3) : S n 1 = n 0 := rfl
  have hc₂ (n : Space3) : S n 2 = n 2 := rfl
  have hphase (n : Space3) : plane k (r • S n) = plane k (r • n) := by
    unfold plane
    rw [real_inner_smul_right, real_inner_smul_right]
    change cis (r * ⟪ρ • axialUnit,S n⟫_ℝ) = cis (r * ⟪ρ • axialUnit,n⟫_ℝ)
    simp only [axialInner, hc₂]
  have hsum (n : Angle) : F n + F₁ n + F₂ n + F₃ n = -(2 * (C : ℂ)) * G n := by
    have hn : (n.val 0)^2 + (n.val 1)^2 + (n.val 2)^2 = 1 := by
      have h : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
      have hs := EuclideanSpace.real_norm_sq_eq n.val
      rw [h, one_pow, Fin.sum_univ_three] at hs
      exact hs.symm
    have h := oddQuadrupoleMixedEntry_screenAverage Q hQ p q (n.val 0) (n.val 1) (n.val 2) hn
    unfold F₃ F₂ F₁ F G
    simp only [skyMap, hc₀, hc₁, hc₂, neg_neg, hphase]
    have h' := congrArg (fun t : ℝ => (t : ℂ)) h
    push_cast at h' ⊢
    change _ = -(2 * (dot3 (screenMatrix p q) (axialOddHessian Q) : ℂ)) * _
    linear_combination 4 * plane k (r • n.val) * h'
  have hF : Continuous F := by
    unfold F oddQuadrupoleMixedEntry
    simp only [angularPoint, screenMatrix, crossMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.neg_apply, Matrix.of_apply]
    apply Continuous.mul
    · apply Complex.continuous_ofReal.comp
      have hn (i : Axis) : Continuous fun n : Angle => n.val i :=
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
      fun_prop (disch := exact hn _)
    · exact (plane_continuous k).comp ((continuous_const_smul r).comp continuous_subtype_val)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hI : Integrable F solid :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := skyEquiv_preserving S
  have hI₁ : Integrable F₁ solid := (hp.integrable_comp_emb (skyEquiv S).measurableEmbedding).2 hI
  have hI₂ : Integrable F₂ solid := (hp.integrable_comp_emb (skyEquiv S).measurableEmbedding).2 hI₁
  have hI₃ : Integrable F₃ solid := (hp.integrable_comp_emb (skyEquiv S).measurableEmbedding).2 hI₂
  have hF₁ : (∫ n, F₁ n ∂solid) = ∫ n, F n ∂solid := hp.integral_comp' F
  have hF₂ : (∫ n, F₂ n ∂solid) = ∫ n, F₁ n ∂solid := hp.integral_comp' F₁
  have hF₃ : (∫ n, F₃ n ∂solid) = ∫ n, F₂ n ∂solid := hp.integral_comp' F₂
  have hi := integral_congr_ae (ae_of_all solid hsum)
  have hI₀₁ : Integrable (fun n => F n + F₁ n) solid := hI.add hI₁
  have hI₀₁₂ : Integrable (fun n => F n + F₁ n + F₂ n) solid := hI₀₁.add hI₂
  rw [integral_add hI₀₁₂ hI₃, integral_add hI₀₁ hI₂, integral_add hI hI₁,
    hF₃, hF₂, hF₁, integral_const_mul] at hi
  have hG : (∫ n, G n ∂solid) = oddZonalPlane k r := by
    unfold oddZonalPlane
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      dsimp only [G, k]
      rw [axialInner, norm_smul, axialUnit_norm, mul_one, Real.norm_of_nonneg hρ.le,
        mul_comm ρ, mul_div_cancel_right₀ _ hρ.ne']
  change (∫ n, F n ∂solid) = -(C : ℂ) / 2 * oddZonalPlane k r
  rw [hG] at hi
  linear_combination hi / 4

private theorem thirdMoment_eq (k : Space3) {r : ℝ} (hr : 0 < r) :
    3 * sphereMoment 2 k r + (r : ℂ) * sphereMoment 3 k r =
      -(‖k‖ : ℂ)^2 * (sphereMoment 0 k r + (r : ℂ) * sphereMoment 1 k r) := by
  let F (r : ℝ) := 2 * sphereMoment 1 k r + (r : ℂ) * sphereMoment 2 k r
  let G (r : ℝ) := -(‖k‖ : ℂ)^2 * radialPlane k r
  have he : F =ᶠ[𝓝 r] G := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have hA := (sphereMoment_hasDeriv 0 k t).add
      ((hasDerivAt_id' t).ofReal_comp.mul (sphereMoment_hasDeriv 1 k t))
    change HasDerivAt (radialPlaneD k) _ t at hA
    have he := hA.deriv.symm.trans (radialPlaneD_hasDeriv k ht).deriv
    dsimp only [F, G]
    simpa only [Nat.zero_add, Complex.ofReal_one, one_mul, two_mul, add_assoc] using he
  have hF := ((sphereMoment_hasDeriv 1 k r).const_mul 2).add
    ((hasDerivAt_id' r).ofReal_comp.mul (sphereMoment_hasDeriv 2 k r))
  have hG := (radialPlane_hasDeriv k r).const_mul (-(‖k‖ : ℂ)^2)
  have hh := hF.deriv.symm.trans (he.deriv_eq.trans hG.deriv)
  simp only [radialPlaneD, Nat.reduceAdd, Complex.ofReal_one, one_mul] at hh
  linear_combination hh

/-- The cubic zonal projection reduces exactly to the quadrupole plane
kernel. This is spherical integration by parts in the momentum coordinate
in its invariant, differentiated plane-moment form. -/
theorem oddZonalPlane_eq (k : Space3) (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    Complex.I * (‖k‖ : ℂ) * (r : ℂ) * oddZonalPlane k r =
      2 * scalarQuadrupoleZonalPlane k r := by
  let q := (‖k‖ : ℂ)
  let hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  let M (d : ℕ) := sphereMoment d k r
  let E (n : Angle) : ℂ := plane k (r • n.val)
  have hcE : Continuous E := (plane_continuous k).comp ((continuous_const_smul r).comp
    continuous_subtype_val)
  have hcA : Continuous (phaseSlope k) := by unfold phaseSlope; fun_prop
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hM (d : ℕ) : Integrable (fun n => phaseSlope k n ^ d * E n) solid :=
    ((hcA.pow d).mul hcE).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hOdd : (Complex.I * q) * oddZonalPlane k r = M 1 + M 3 / q^2 := by
    have h₁ : Integrable (fun n => phaseSlope k n * E n) solid := by
      simpa only [pow_one] using hM 1
    calc
      _ = ∫ n, phaseSlope k n * E n + (q^2)⁻¹ * (phaseSlope k n ^ 3 * E n) ∂solid := by
        unfold oddZonalPlane
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun n => by
          dsimp only [E]
          push_cast
          unfold phaseSlope
          field_simp [hq, show (‖k‖ : ℂ) ≠ 0 from hq]
          dsimp only [q]
          ring_nf
          rw [Complex.I_sq]
          ring
      _ = _ := by
        rw [integral_add h₁ ((hM 3).const_mul _), integral_const_mul]
        simp only [M, sphereMoment, E, pow_one, div_eq_mul_inv, mul_comm]
  have hEven : 2 * scalarQuadrupoleZonalPlane k r = -M 0 - 3 * M 2 / q^2 := by
    have h₀ : Integrable (fun n => -(E n)) solid :=
      hcE.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ n, -(E n) - (3 / q^2) * (phaseSlope k n ^ 2 * E n) ∂solid := by
        unfold scalarQuadrupoleZonalPlane
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun n => by
          dsimp only [E]
          push_cast
          unfold phaseSlope
          field_simp [hq, show (‖k‖ : ℂ) ≠ 0 from hq]
          rw [Complex.I_sq]
          dsimp only [q]
          ring
      _ = _ := by
        rw [integral_sub h₀ ((hM 2).const_mul _), integral_const_mul, integral_neg]
        simp only [M, sphereMoment, E, pow_zero, one_mul]
        ring
  have h3 := thirdMoment_eq k hr
  change 3 * M 2 + (r : ℂ) * M 3 = -q^2 * (M 0 + (r : ℂ) * M 1) at h3
  change Complex.I * q * (r : ℂ) * oddZonalPlane k r = _
  rw [mul_right_comm (Complex.I * q), hOdd, hEven]
  field_simp [hq]
  linear_combination h3

end QG.Scalar.Laboratory
