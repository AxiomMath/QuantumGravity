import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAnnularForm

/-! The relative commutator of a neighboring spectral block costs only
the oscillation of the graph weight on the two intervals. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

/-- Subtract a common real scalar from the graph weight on the two
sides of a block. This uses only three one-variable multiplier bounds,
so it also applies to the nonsmooth minimum used to cap graph weights. -/
theorem wickVertexDyadic_relativeBlock {H : Hilbert} (U B D R : Op H)
    (hD : D.adjoint = D) {δ η a : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (ha : 0 < a)
    (x y : H.E)
    (hR : ‖B (R y)‖ ≤ a⁻¹ * ‖B y‖)
    (hDx : ‖B (D x - a • x)‖ ≤ (a * η) * ‖B x‖)
    (hRy : ‖B (a • R y - y)‖ ≤ η * ‖B y‖)
    (h₁ : ‖⟪D x - a • x, U (R y)⟫_ℂ‖ ≤
      δ * (‖B (D x - a • x)‖ * ‖B (R y)‖))
    (h₂ : ‖⟪x, U (a • R y - y)⟫_ℂ‖ ≤
      δ * (‖B x‖ * ‖B (a • R y - y)‖)) :
    ‖⟪x, D (U (R y)) - U y⟫_ℂ‖ ≤ 2 * δ * η * (‖B x‖ * ‖B y‖) := by
  have hSplit : ⟪x, D (U (R y)) - U y⟫_ℂ =
      ⟪D x - a • x, U (R y)⟫_ℂ + ⟪x, U (a • R y - y)⟫_ℂ := by
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hD,
      inner_sub_left, map_sub, U.map_smul_of_tower, inner_sub_right,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_real_left, inner_smul_real_right]
    ring
  have hFirst := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hDx hR (norm_nonneg _) (mul_nonneg (mul_nonneg ha.le hη) (norm_nonneg _))) hδ)
  have hSecond := h₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hRy (norm_nonneg _)) hδ)
  rw [hSplit]
  refine (norm_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq ?_)
  field_simp [ne_of_gt ha]
  ring

/-- Prefix length does not enter the relative commutator after the two
normalized shell weights are summed by their common Bessel inequality. -/
theorem wickVertexDyadic_relativeSum {H : Hilbert} {ι : Type*} (s : Finset ι)
    (U B : ι → Op H) (D : Op H) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hBessel : ∀ x : H.E, ∑ i ∈ s, ‖B i x‖^2 ≤ K * ‖x‖^2)
    (hComm : ∀ i ∈ s, ∀ x y : H.E,
      ‖⟪x, D (U i y) - U i (D y)⟫_ℂ‖ ≤ C * (‖B i x‖ * ‖B i (D y)‖))
    (y : H.E) :
    ‖D ((∑ i ∈ s, U i) y) - (∑ i ∈ s, U i) (D y)‖ ≤ (C * K) * ‖D y‖ := by
  have hForm (x : H.E) : ‖⟪x, D ((∑ i ∈ s, U i) y) - (∑ i ∈ s, U i) (D y)⟫_ℂ‖ ≤
      (C * K) * (‖x‖ * ‖D y‖) := by
    simp only [sum_apply, map_sum, ← Finset.sum_sub_distrib, inner_sum]
    calc
      _ ≤ ∑ i ∈ s, ‖⟪x, D (U i y) - U i (D y)⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, C * (‖B i x‖ * ‖B i (D y)‖) :=
        Finset.sum_le_sum fun i hi => hComm i hi x y
      _ ≤ C * (Real.sqrt (∑ i ∈ s, ‖B i x‖^2) * Real.sqrt (∑ i ∈ s, ‖B i (D y)‖^2)) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hC
        simpa only [Real.sqrt_sq (norm_nonneg _)] using
          Real.sum_sqrt_mul_sqrt_le s (fun i => sq_nonneg ‖B i x‖)
            (fun i => sq_nonneg ‖B i (D y)‖)
      _ ≤ _ := by
        have hU := Real.sqrt_le_sqrt (hBessel x)
        have hV := Real.sqrt_le_sqrt (hBessel (D y))
        rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)] at hU hV
        refine (mul_le_mul_of_nonneg_left (mul_le_mul hU hV (Real.sqrt_nonneg _) (by positivity))
          hC).trans_eq ?_
        rw [show (Real.sqrt K * ‖x‖) * (Real.sqrt K * ‖D y‖) =
          (Real.sqrt K)^2 * (‖x‖ * ‖D y‖) by ring, Real.sq_sqrt hK, mul_assoc]
  let z := D ((∑ i ∈ s, U i) y) - (∑ i ∈ s, U i) (D y)
  have h := hForm z
  change ‖⟪z, z⟫_ℂ‖ ≤ (C * K) * (‖z‖ * ‖D y‖) at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
  change ‖z‖ ≤ _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
      (by nlinarith only [h])

end QG.Scalar.Fields
