import QG.Witness.Ports
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.Normed.Ring.Units

/-! Volume V, filling a kinetic window. The simultaneous polar normalization preserves the
conjugation exchanging the two lists. Its synthesis error is bounded by the Gram defect in
operator norm. -/

noncomputable section

open Function QG.ScalarModel
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace QG.Scalar.Binding.PressureFillingConjugatePolar

open ContinuousLinearMap

variable {H K : Hilbert}

private theorem anti_inner (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (x y : H.E) :
    ⟪J x, J y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J x) (J y),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y]
  have hAdd : ‖J x + J y‖ = ‖x + y‖ := by rw [← map_add, J.norm_map]
  have hSub : ‖J x - J y‖ = ‖x - y‖ := by rw [← map_sub, J.norm_map]
  have hPlus : ‖J x + Complex.I • J y‖ = ‖x - Complex.I • y‖ := by
    rw [← J.norm_map (x - Complex.I • y), map_sub, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hMinus : ‖J x - Complex.I • J y‖ = ‖x + Complex.I • y‖ := by
    rw [← J.norm_map (x + Complex.I • y), map_add, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  simp only [RCLike.I_to_complex, hAdd, hSub, hPlus, hMinus, map_div₀, map_add,
    map_sub, map_mul, map_pow, RCLike.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem inner_anti_swap (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (hJ : Involutive J) (x y : H.E) : ⟪J x, y⟫_ℂ = conj ⟪x, J y⟫_ℂ := by
  rw [← anti_inner J x (J y), hJ y]

private theorem anti_swap_inner (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (hJ : Involutive J) (x y : H.E) : ⟪x, J y⟫_ℂ = conj ⟪J x, y⟫_ℂ := by
  rw [← anti_inner J (J x) y, hJ x]

private theorem gram_commutes (V : H.E →L[ℂ] K.E)
    (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (hJ : Involutive J) (hC : Involutive C) (hV : ∀ x, V (J x) = C (V x)) :
    Function.Commute (V.adjoint.comp V) J := by
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪V.adjoint (V (J x)), y⟫_ℂ = ⟪J (V.adjoint (V x)), y⟫_ℂ
  rw [inner_anti_swap J hJ, V.adjoint_inner_left, V.adjoint_inner_left, hV x,
    inner_anti_swap C hC, ← hV y]

private def conjugated (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (T : Op H) : Op H where
  toLinearMap :=
    { toFun := fun x => J (T (J x))
      map_add' x y := by simp
      map_smul' z x := by
        simp only [J.map_smulₛₗ, map_smul, starRingEnd_apply, star_star, RingHom.id_apply] }
  cont := J.continuous.comp (T.continuous.comp J.continuous)

private theorem sqrt_commutes (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (hJ : Involutive J) {G : Op H} (hG : 0 ≤ G) (hGJ : Function.Commute G J) :
    Function.Commute (⇑(CFC.sqrt G : Op H)) J := by
  let S := CFC.sqrt G
  have hS : 0 ≤ S := CFC.sqrt_nonneg G
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG
  let R := conjugated J S
  have hR : 0 ≤ R := by
    apply nonneg_iff_isPositive.mpr
    have hP := nonneg_iff_isPositive.mp hS
    refine isPositive_def.mpr ⟨?_, ?_⟩
    · intro x y
      change ⟪J (S (J x)), y⟫_ℂ = ⟪x, J (S (J y))⟫_ℂ
      calc
        _ = conj ⟪S (J x), J y⟫_ℂ := inner_anti_swap J hJ _ _
        _ = conj ⟪J x, S (J y)⟫_ℂ := congrArg conj (hP.inner_left_eq_inner_right _ _)
        _ = _ := (anti_swap_inner J hJ _ _).symm
    · intro x
      change 0 ≤ (⟪J (S (J x)), x⟫_ℂ).re
      rw [inner_anti_swap J hJ, Complex.conj_re]
      exact hP.re_inner_nonneg_left (J x)
  have hRR : R * R = G := by
    ext x
    change J (S (J (J (S (J x))))) = G x
    rw [hJ, show S (S (J x)) = G (J x) from DFunLike.congr_fun hSS _, hGJ x, hJ]
  have he : R = S := (CFC.sqrt_unique hRR hR).symm
  intro x
  have hx := DFunLike.congr_fun he (J x)
  change J (S (J (J x))) = S (J x) at hx
  rw [hJ] at hx
  exact hx.symm

private theorem sqrt_sub_one_le {G : Op H} (hG : 0 ≤ G) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (hDefect : ‖G - 1‖ ≤ δ) : ‖CFC.sqrt G - 1‖ ≤ δ := by
  let B : Op H := (1 - δ) • (1 : Op H)
  let D : Op H := (1 + δ) • (1 : Op H)
  have hB : 0 ≤ B := smul_nonneg (sub_nonneg.mpr hδ₁) zero_le_one
  have hD : 0 ≤ D := smul_nonneg (add_nonneg zero_le_one hδ) zero_le_one
  have hGsa : IsSelfAdjoint (G - 1) := hG.isSelfAdjoint.sub (show IsSelfAdjoint (1 : Op H) from star_one _)
  have hn : (‖G - 1‖ : ℝ) • (1 : Op H) ≤ δ • (1 : Op H) :=
    smul_le_smul_of_nonneg_right hDefect zero_le_one
  have hLo : -(δ • (1 : Op H)) ≤ G - 1 := by
    apply (neg_le_neg hn).trans
    simpa only [Algebra.algebraMap_eq_smul_one] using hGsa.neg_algebraMap_norm_le_self
  have hHi : G - 1 ≤ δ • (1 : Op H) := by
    apply le_trans _ hn
    simpa only [Algebra.algebraMap_eq_smul_one] using hGsa.le_algebraMap_norm_self
  have hLow : B ≤ G := calc
    B = -(δ • (1 : Op H)) + 1 := by simp [B, sub_smul, sub_eq_add_neg, add_comm]
    _ ≤ (G - 1) + 1 := add_le_add_left hLo 1
    _ = G := sub_add_cancel _ _
  have hHigh : G ≤ D := calc
    G = (G - 1) + 1 := (sub_add_cancel G 1).symm
    _ ≤ δ • (1 : Op H) + 1 := add_le_add_left hHi 1
    _ = D := by simp [D, add_smul, add_comm]
  have hBB : B * B ≤ G := by
    apply le_trans _ hLow
    change ((1 - δ) • (1 : Op H)) * ((1 - δ) • (1 : Op H)) ≤ B
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    exact smul_le_smul_of_nonneg_right
      (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]) zero_le_one
  have hDD : G ≤ D * D := by
    apply hHigh.trans
    change D ≤ ((1 + δ) • (1 : Op H)) * ((1 + δ) • (1 : Op H))
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    exact smul_le_smul_of_nonneg_right (by nlinarith only [hδ, sq_nonneg δ]) zero_le_one
  have hSLo : B ≤ CFC.sqrt G := by
    simpa only [CFC.sqrt_mul_self B hB] using CFC.sqrt_le_sqrt _ _ hBB
  have hSHi : CFC.sqrt G ≤ D := by
    simpa only [CFC.sqrt_mul_self D hD] using CFC.sqrt_le_sqrt _ _ hDD
  have hlo : -(δ • (1 : Op H)) ≤ CFC.sqrt G - 1 := by
    apply le_sub_iff_add_le.mpr
    convert hSLo using 1
    simp [B, sub_smul, sub_eq_add_neg, add_comm]
  have hhi : CFC.sqrt G - 1 ≤ δ • (1 : Op H) := by
    apply sub_le_iff_le_add.mpr
    convert hSHi using 1
    simp [D, add_smul, add_comm]
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le hlo hhi
    ((CFC.sqrt_nonneg G).isSelfAdjoint.sub (show IsSelfAdjoint (1 : Op H) from star_one _))
  rw [norm_neg, max_self, norm_smul, Real.norm_of_nonneg hδ] at h
  exact h.trans (mul_le_of_le_one_right hδ norm_id_le)

/-- Polar normalization of a synthesis with Gram defect below one.
The positive inverse of the Gram square root gives an isometry on the
entire coefficient space and costs at most the same operator-norm defect. -/
theorem polar_correction (V : H.E →L[ℂ] K.E) {δ : ℝ} (hδ₁ : δ < 1)
    (hDefect : ‖V.adjoint.comp V - 1‖ ≤ δ) :
    let S := CFC.sqrt (V.adjoint.comp V)
    ∃ (R : Op H) (W : Iso H K), 0 ≤ R ∧ R * S = 1 ∧ S * R = 1 ∧
      W.toContinuousLinearMap = V.comp R ∧ ‖W.toContinuousLinearMap - V‖ ≤ δ := by
  let G := V.adjoint.comp V
  let S := CFC.sqrt G
  change ∃ (R : Op H) (W : Iso H K), 0 ≤ R ∧ R * S = 1 ∧ S * R = 1 ∧
    W.toContinuousLinearMap = V.comp R ∧ ‖W.toContinuousLinearMap - V‖ ≤ δ
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hDefect
  have hG : 0 ≤ G := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self V)
  have hS : 0 ≤ S := CFC.sqrt_nonneg G
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG
  have hSAdj : S.adjoint = S := hS.isSelfAdjoint.adjoint_eq
  have hSDefect : ‖S - 1‖ ≤ δ := sqrt_sub_one_le hG hδ hδ₁.le hDefect
  have hGunit : IsUnit G := by
    have hsmall : ‖1 - G‖ < 1 := by rw [norm_sub_rev]; exact hDefect.trans_lt hδ₁
    rw [show G = 1 - (1 - G) from (sub_sub_cancel 1 G).symm]
    exact (Units.oneSub _ hsmall).isUnit
  obtain ⟨Q, hQ⟩ : IsUnit S := isUnit_mul_self_iff.mp (hSS.symm ▸ hGunit)
  let R : Op H := ↑Q⁻¹
  have hR : 0 ≤ R := CFC.inv_nonneg_of_nonneg Q (hQ ▸ hS)
  have hRS : R * S = 1 := by rw [← hQ]; exact Units.inv_mul Q
  have hSR : S * R = 1 := by rw [← hQ]; exact Units.mul_inv Q
  have hRSx (x : H.E) : R (S x) = x := DFunLike.congr_fun hRS x
  have hSRx (x : H.E) : S (R x) = x := DFunLike.congr_fun hSR x
  let F := V.comp R
  have hNorm (x : H.E) : ‖V x‖ = ‖S x‖ := by
    rw [apply_norm_eq_sqrt_inner_adjoint_right, apply_norm_eq_sqrt_inner_adjoint_right, hSAdj]
    change Real.sqrt (⟪x, G x⟫_ℂ).re = Real.sqrt (⟪x, (S * S) x⟫_ℂ).re
    rw [hSS]
  have hIso (x : H.E) : ‖F x‖ = ‖x‖ := by
    change ‖V (R x)‖ = ‖x‖
    rw [hNorm, hSRx]
  let W : Iso H K := ⟨F.toLinearMap, hIso⟩
  refine ⟨R, W, hR, hRS, hSR, rfl, ?_⟩
  · have hDist : ‖V - W.toContinuousLinearMap‖ ≤ δ := by
      refine ContinuousLinearMap.opNorm_le_bound _ hδ (fun x => ?_)
      have hx : V x - W x = W ((S - 1) x) := by
        have hWS : W (S x) = V x := by change V (R (S x)) = V x; rw [hRSx]
        simp only [sub_apply, one_apply_eq_self, map_sub, hWS]
      change ‖V x - W x‖ ≤ δ * ‖x‖
      rw [hx, W.norm_map]
      exact (S - 1).le_of_opNorm_le hSDefect x
    simpa only [norm_sub_rev] using hDist

/-- A joint synthesis with Gram defect at most `δ < 1` has a simultaneous
polar correction by the positive inverse of the Gram square root.
The corrected synthesis intertwines both conjugations and differs from the
original synthesis by at most `δ` in operator norm, independently of dimension. -/
theorem conjugate_polar_correction (V : H.E →L[ℂ] K.E)
    (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (hJ : Involutive J) (hC : Involutive C) (hV : ∀ x, V (J x) = C (V x))
    {δ : ℝ} (hδ₁ : δ < 1) (hDefect : ‖V.adjoint.comp V - 1‖ ≤ δ) :
    let S := CFC.sqrt (V.adjoint.comp V)
    ∃ (R : Op H) (W : Iso H K), 0 ≤ R ∧ R * S = 1 ∧ S * R = 1 ∧
      W.toContinuousLinearMap = V.comp R ∧
      ‖W.toContinuousLinearMap - V‖ ≤ δ ∧
      (∀ x, R (J x) = J (R x)) ∧ (∀ x, W (J x) = C (W x)) := by
  let G := V.adjoint.comp V
  let S := CFC.sqrt G
  obtain ⟨R, W, hR, hRS, hSR, hW, hDist⟩ := polar_correction V hδ₁ hDefect
  have hG : 0 ≤ G := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self V)
  have hRSx (x : H.E) : R (S x) = x := DFunLike.congr_fun hRS x
  have hSRx (x : H.E) : S (R x) = x := DFunLike.congr_fun hSR x
  have hSJ : Function.Commute S J := sqrt_commutes J hJ hG (gram_commutes V J C hJ hC hV)
  have hRJ (x : H.E) : R (J x) = J (R x) := by
    apply (show Injective S from (show LeftInverse R S from hRSx).injective)
    rw [hSRx, hSJ (R x), hSRx]
  refine ⟨R, W, hR, hRS, hSR, hW, hDist, hRJ, fun x => ?_⟩
  change W.toContinuousLinearMap (J x) = C (W.toContinuousLinearMap x)
  rw [hW]
  change V (R (J x)) = C (V (R x))
  rw [hRJ, hV]

end QG.Scalar.Binding.PressureFillingConjugatePolar
