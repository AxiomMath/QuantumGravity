import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveTimeProjection

/-! Sharp spectral comparison at the original optical half threshold. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 520000

open QG.ScalarModel QG.Scalar.Microscopic QG.Scalar.Binding.PressureHardExterior MeasureTheory
open scoped ComplexOrder InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinHalfThreshold

open private square_le_one diag_smul from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison

private theorem lineTaper_norm_le {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hχ₁ : ∀ t, ‖χ t‖ ≤ 1) : ‖lineTaper hχ hχ₁‖ ≤ 1 := by
  unfold lineTaper
  apply LinearMap.mkContinuous_norm_le
  norm_num

private theorem timeWindow_norm_le {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hχ₁ : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) : ‖QG.Scalar.Microscopic.timeWindow hχ hχ₁ t‖ ≤ 1 := by
  rw [QG.Scalar.Microscopic.timeWindow]
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
  let T := lineTaper hχ hχ₁
  have hF : ‖F‖ ≤ 1 := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hInner : ‖F.comp T‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul hF (lineTaper_norm_le hχ hχ₁) (norm_nonneg _) zero_le_one)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul (lineTaper_norm_le _ _) hInner (norm_nonneg _) zero_le_one)

private theorem positive_of_re_inner {H : Hilbert} {A : Op H}
    (hA : IsSelfAdjoint A) (h : ∀ v, 0 ≤ (⟪v, A v⟫_ℂ).re) : 0 ≤ A := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨hA, fun v => ?_⟩
  have hPair := A.adjoint_inner_right v v
  rw [hA.adjoint_eq] at hPair
  rw [← hPair]
  exact Complex.nonneg_iff.mpr ⟨h v, (hA.isSymmetric.im_inner_self_apply v).symm⟩

private theorem of_diag_le {H : Hilbert} {A B : Op H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B)
    (h : ∀ v, (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re) : A ≤ B := by
  refine sub_nonneg.mp (positive_of_re_inner (hB.sub hA) fun v => ?_)
  rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
  exact h v

private theorem selfAdjoint_real_smul {H : Hilbert} {A : Op H} (hA : IsSelfAdjoint A)
    (r : ℝ) : IsSelfAdjoint (r • A) := by
  change star (r • A) = r • A
  rw [star_smul, star_trivial, hA.star_eq]

private theorem compression_le {H : Hilbert} {P A : Op H}
    (hP : IsStarProjection P) (hA : IsSelfAdjoint A) {a : ℝ}
    (h : ∀ v, (⟪P v, A (P v)⟫_ℂ).re ≤ a * ‖P v‖ ^ 2) :
    P * A * P ≤ a • P := by
  apply of_diag_le
  · change star (P * A * P) = P * A * P
    rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, hA.star_eq, mul_assoc]
  · exact selfAdjoint_real_smul hP.isSelfAdjoint a
  · intro v
    simp only [mul_apply_eq_comp, smul_apply, diag_smul]
    have hPair (v w : H.E) : ⟪v, P w⟫_ℂ = ⟪P v, w⟫_ℂ := by
      have he := P.adjoint_inner_right v w
      rwa [hP.isSelfAdjoint.adjoint_eq] at he
    rw [hPair v (A (P v))]
    have hP₂ : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem.eq v
    have hD : (⟪v, P v⟫_ℂ).re = ‖P v‖ ^ 2 := by
      calc
        _ = (⟪v, P (P v)⟫_ℂ).re := by rw [hP₂]
        _ = _ := by
          rw [hPair v (P v)]
          exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hD]
    exact h v

/-- Volume V's two operator inequalities at the original half threshold.
The equality fibre is in the selected subspace. -/
theorem half_threshold_order {H : Hilbert} {A : Op H}
    (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1) :
    let P := sharpWaveCut A (1 / 2)
    1 - P ≤ (2 : ℝ) • (1 - A) ∧ P ≤ (2 : ℝ) • A := by
  let P := sharpWaveCut A (1 / 2)
  change 1 - P ≤ (2 : ℝ) • (1 - A) ∧ P ≤ (2 : ℝ) • A
  have hA := IsSelfAdjoint.of_nonneg hA₀
  have hP : IsStarProjection P := sharpWaveCut_project _ _
  have hComm : Commute P A := sharpWaveCut_commutes hA _
  have hR : (1 - P) * A * (1 - P) ≤ (1 / 2 : ℝ) • (1 - P) := by
    refine compression_le hP.one_sub hA fun v => ?_
    rw [sub_apply, one_apply_eq_self]
    by_cases hv : v - P v = 0
    · simp [hv]
    exact (sharpWaveCut_left hA (1 / 2) v hv).le
  have hL : P * (1 - A) * P ≤ (1 / 2 : ℝ) • P := by
    refine compression_le hP ((show IsSelfAdjoint (1 : Op H) from star_one _).sub hA) fun v => ?_
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re]
    rw [show (⟪P v, P v⟫_ℂ).re = ‖P v‖ ^ 2 from
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm]
    have h := sharpWaveCut_right hA (1 / 2) v
    linarith only [h]
  have hUpper := threshold_majorant A P hA₁ hP hComm.symm (1 / 2) hR
  have hCompl : Commute (1 - A) (1 - P) := by
    change (1 - A) * (1 - P) = (1 - P) * (1 - A)
    simp only [sub_mul, mul_sub, one_mul, mul_one, hComm.eq]
    abel
  have hUpper' := threshold_majorant (1 - A) (1 - P) (sub_le_self _ hA₀)
    hP.one_sub hCompl (1 / 2) (by simpa only [sub_sub_cancel] using hL)
  constructor
  · have ht := smul_le_smul_of_nonneg_left hUpper (by norm_num : (0 : ℝ) ≤ 2)
    have he : (2 : ℝ) • ((1 / 2 : ℝ) • (1 : Op H) + (1 - 1 / 2 : ℝ) • P) =
        1 + P := by module
    rw [he] at ht
    have hf : (2 : ℝ) • (1 - A) - (1 - P) = (1 + P) - (2 : ℝ) • A := by module
    exact sub_nonneg.mp (hf ▸ sub_nonneg.mpr ht)
  · have ht := smul_le_smul_of_nonneg_left hUpper' (by norm_num : (0 : ℝ) ≤ 2)
    have he : (2 : ℝ) • ((1 / 2 : ℝ) • (1 : Op H) + (1 - 1 / 2 : ℝ) • (1 - P)) =
        (2 : ℝ) • 1 - P := by module
    rw [he] at ht
    have hf : (2 : ℝ) • A - P = ((2 : ℝ) • 1 - P) - (2 : ℝ) • (1 - A) := by module
    exact sub_nonneg.mp (hf ▸ sub_nonneg.mpr ht)

/-- The literal physical opening inherits the bound with the smooth
optical window, prior to transporting the line to each direction. -/
theorem timeSelector_order {χ : ℝ → ℂ} (hχ : Measurable χ)
    (hχ₁ : ∀ t, ‖χ t‖ ≤ 1) (t : ℝ) :
    1 - timeSelector hχ hχ₁ t ≤ (2 : ℝ) • (1 - speedOperator hχ hχ₁ t) ∧
      timeSelector hχ hχ₁ t ≤ (2 : ℝ) • speedOperator hχ hχ₁ t :=
  half_threshold_order (speedOperator_positive hχ hχ₁ t)
    (square_le_one (timeWindow_norm_le hχ hχ₁ t))

end QG.Scalar.Evaporation.ClockJoinHalfThreshold
