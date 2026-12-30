import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedPolar

/-! Filling modes. The simultaneous polar correction transfers motion displacement from the
original half to the whole two-copy Hilbert carrier. -/

noncomputable section

open QG.ScalarModel
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPairedOffsets

open PressureFillingPairedPolar (pairHilbert pairMate pairSynthesis pair_polar_gram reflected side)
open private pair_norm_sq pairSynthesis_apply reflected_apply from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedPolar

variable {H K : Hilbert}

private theorem bank_norm_sum (u : (pairHilbert H).E) :
    ‖u false‖ + ‖u true‖ ≤ Real.sqrt 2 * ‖u‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num), pair_norm_sq u]
  nlinarith only [sq_nonneg (‖u false‖ - ‖u true‖)]

/-- An offset on the original half controls the whole uncorrected pair
when the motion commutes with the mate on that half. -/
theorem pairSynthesis_motion_offset (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (U : Unitary K K) {d : ℝ} (hd : 0 ≤ d)
    (hMate : ∀ u, U (C (L u)) = C (U (L u)))
    (hOffset : ∀ u, ‖U (L u) - L u‖ ≤ d * ‖u‖) (u : (pairHilbert H).E) :
    ‖U (pairSynthesis L J C u) - pairSynthesis L J C u‖ ≤ Real.sqrt 2 * d * ‖u‖ := by
  have hReflected (v : H.E) : ‖U (reflected L J C v) - reflected L J C v‖ ≤ d * ‖v‖ := by
    rw [reflected_apply, hMate, ← map_sub, C.norm_map, ← J.norm_map v]
    exact hOffset (J v)
  rw [pairSynthesis_apply, map_add]
  calc
    _ = ‖(U (L (u false)) - L (u false)) +
        (U (reflected L J C (u true)) - reflected L J C (u true))‖ := by
      congr 1
      abel
    _ ≤ d * ‖u false‖ + d * ‖u true‖ :=
      (norm_add_le _ _).trans (add_le_add (hOffset _) (hReflected _))
    _ = d * (‖u false‖ + ‖u true‖) := by ring
    _ ≤ d * (Real.sqrt 2 * ‖u‖) := mul_le_mul_of_nonneg_left (bank_norm_sum u) hd
    _ = _ := by ring

private theorem synthesis_lower_norm (V : H.E →L[ℂ] K.E) {e : ℝ}
    (he : e ≤ 1) (hGram : ‖V.adjoint.comp V - 1‖ ≤ e) (u : H.E) :
    Real.sqrt (1-e) * ‖u‖ ≤ ‖V u‖ := by
  let Q := V.adjoint.comp V - 1
  have hRe : (⟪Q u,u⟫_ℂ).re = ‖V u‖ ^ 2 - ‖u‖ ^ 2 := by
    change (⟪V.adjoint (V u) - u,u⟫_ℂ).re = _
    rw [inner_sub_left, V.adjoint_inner_left, Complex.sub_re]
    simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hAbs : |‖V u‖ ^ 2 - ‖u‖ ^ 2| ≤ e * ‖u‖ ^ 2 := by
    calc
      _ = |(⟪Q u,u⟫_ℂ).re| := by rw [hRe]
      _ ≤ ‖⟪Q u,u⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Q u‖ * ‖u‖ := norm_inner_le_norm ..
      _ ≤ (e * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (Q.le_of_opNorm_le hGram u) (norm_nonneg _)
      _ = _ := by ring
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr he)]
  linarith [neg_abs_le (‖V u‖ ^ 2 - ‖u‖ ^ 2)]

/-- Any isometric synthesis factored through the original pair has a
multiplicative motion offset. The same corrected map works for every motion
with the stated commutation and uncorrected offset. -/
theorem polar_motion_offset (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) K)
    {e : ℝ} (he : e < 1)
    (hGram : let V := pairSynthesis L J C; ‖V.adjoint.comp V - 1‖ ≤ e)
    (hW : W.toContinuousLinearMap = (pairSynthesis L J C).comp R)
    (U : Unitary K K) {d : ℝ} (hd : 0 ≤ d)
    (hMate : ∀ u, U (C (L u)) = C (U (L u)))
    (hOffset : ∀ u, ‖U (L u) - L u‖ ≤ d * ‖u‖) (u : (pairHilbert H).E) :
    ‖U (W u) - W u‖ ≤ (Real.sqrt 2 * d / Real.sqrt (1-e)) * ‖u‖ := by
  let V := pairSynthesis L J C
  have hFactor : W u = V (R u) := DFunLike.congr_fun hW u
  have hs : 0 < Real.sqrt (1-e) := Real.sqrt_pos_of_pos (sub_pos.mpr he)
  have hR : ‖R u‖ ≤ ‖u‖ / Real.sqrt (1-e) := by
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm, ← W.norm_map u, hFactor]
    exact synthesis_lower_norm V he.le hGram (R u)
  rw [hFactor]
  calc
    _ ≤ Real.sqrt 2 * d * ‖R u‖ := pairSynthesis_motion_offset L J C U hd hMate hOffset _
    _ ≤ Real.sqrt 2 * d * (‖u‖ / Real.sqrt (1-e)) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

/-- A Gram defect at most one half gives the coefficient `2d` everywhere
on the corrected pair. -/
theorem polar_motion_offset_half (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) K)
    (hGram : let V := pairSynthesis L J C; ‖V.adjoint.comp V - 1‖ ≤ 1/2)
    (hW : W.toContinuousLinearMap = (pairSynthesis L J C).comp R)
    (U : Unitary K K) {d : ℝ} (hd : 0 ≤ d)
    (hMate : ∀ u, U (C (L u)) = C (U (L u)))
    (hOffset : ∀ u, ‖U (L u) - L u‖ ≤ d * ‖u‖) (u : (pairHilbert H).E) :
    ‖U (W u) - W u‖ ≤ 2 * d * ‖u‖ := by
  refine (polar_motion_offset L J C R W (by norm_num : (1/2 : ℝ) < 1)
    hGram hW U hd hMate hOffset u).trans_eq ?_
  have hscale : Real.sqrt 2 = 2 * Real.sqrt (1 - (1/2 : ℝ)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hscale]
  have h₀ : Real.sqrt (1 - (1/2 : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
  field_simp [h₀]

/-- Both corrected banks inherit the same bound at Gram defect one half. -/
theorem polar_side_motion_offset (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) K)
    (hGram : let V := pairSynthesis L J C; ‖V.adjoint.comp V - 1‖ ≤ 1/2)
    (hW : W.toContinuousLinearMap = (pairSynthesis L J C).comp R)
    (U : Unitary K K) {d : ℝ} (hd : 0 ≤ d)
    (hMate : ∀ u, U (C (L u)) = C (U (L u)))
    (hOffset : ∀ u, ‖U (L u) - L u‖ ≤ d * ‖u‖) (b : Bool) (u : H.E) :
    ‖U (W (side H b u)) - W (side H b u)‖ ≤ 2 * d * ‖u‖ := by
  simpa only [(side H b).norm_map] using
    polar_motion_offset_half L J C R W hGram hW U hd hMate hOffset (side H b u)

/-- A single polar choice intertwines the mates and satisfies every
multiplicative motion offset supplied by the original half. -/
theorem pair_polar_with_motion_offsets (L : Iso H K) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (C : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (hJ : Function.Involutive J) (hC : Function.Involutive C)
    {e : ℝ} (he : e < 1) (hGram : let V := pairSynthesis L J C; ‖V.adjoint.comp V - 1‖ ≤ e) :
    let V := pairSynthesis L J C
    ∃ (R : Op (pairHilbert H)) (W : Iso (pairHilbert H) K),
      W.toContinuousLinearMap = V.comp R ∧ ‖W.toContinuousLinearMap - V‖ ≤ e ∧
      (∀ u, W (pairMate J hJ u) = C (W u)) ∧
      ∀ (U : Unitary K K) (d : ℝ), 0 ≤ d →
        (∀ u, U (C (L u)) = C (U (L u))) →
        (∀ u, ‖U (L u) - L u‖ ≤ d * ‖u‖) →
        ∀ u, ‖U (W u) - W u‖ ≤ (Real.sqrt 2 * d / Real.sqrt (1-e)) * ‖u‖ := by
  intro V
  obtain ⟨R, W, hW, hErr, hSwap⟩ := pair_polar_gram L J C hJ hC (hGram.trans_lt he)
  refine ⟨R, W, hW, hErr.trans hGram, hSwap, ?_⟩
  intro U d hd hMate hOffset u
  exact polar_motion_offset L J C R W he hGram hW U hd hMate hOffset u

end QG.Scalar.Binding.PressureFillingPairedOffsets
