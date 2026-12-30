import QG.Scalar.Scattering.SoftLimits.Packets.SoftLabDenominator
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
import QG.Scalar.Scattering.SoftLimits.Packets.Hard

/-! The physical denominator bound transfers to the unit-scale hard legs. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial

/-- The inverse gap after removing the radial dilation has at most one
logarithmic factor. The unscaled signed pair squares remain nonzero. -/
theorem softScaledGap (A : CollisionData) (c : Constants) (hsmall : A.Rs ≤ 1/2)
    {δ K : ℝ} (hd : 0 < δ) (hK : 0 < K) :
    ∃ C ≥ (0 : ℝ), ∀ a > (0 : ℝ), ∀ (p : Shell 2) (q : Shell 3),
      total p = total q →
      δ * a ≤ invariantMass (total (a • p)) →
      δ * a ^ 5 ≤ markedRho (a • p) (a • q) 2 →
      ‖q 2‖ ≤ K * a ^ 5 →
      markedWindow A c (a • p) (a • q) 2 ≠ 0 →
      (∀ B : Finset (PairIndex 2 3), B.card = 2 → squareMass (signedLegs p q) B ≠ 0) ∧
      (∀ i, i ≠ Sum.inr 2 →
        |((signedLegs p q i).1 - ⟪(signedLegs p q i).2, unitDirection (q 2)⟫_ℝ)⁻¹| ≤
          C * (1 + |Real.log a|)) := by
  let z₀ := c.vertex * δ
  let L := 1 + |Real.log z₀|
  let C := (16 * K / δ ^ 3) * L
  have hz₀ : 0 < z₀ := mul_pos (vertex_pos c) hd
  have hL : 0 ≤ L := add_nonneg zero_le_one (abs_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hK.le)
    (pow_nonneg hd.le 3)) hL
  refine ⟨C, hC, ?_⟩
  intro a ha p q hcon hmass hfraction hsoft hw
  let m := invariantMass (total (a • p))
  let ρ := markedRho (a • p) (a • q) 2
  let ℓ := 1 + Real.log (1 / markedZ c (a • p))
  let N := L * (1 + |Real.log a|)
  have hm : 0 < m := (mul_pos hd ha).trans_le hmass
  have hρ : 0 < ρ := (mul_pos hd (pow_pos ha 5)).trans_le hfraction
  have hN : 0 ≤ N := mul_nonneg hL (add_nonneg zero_le_one (abs_nonneg _))
  have hconA : total (a • p) = total (a • q) := by
    rw [total_smul a ha.le, total_smul a ha.le, hcon]
  obtain ⟨_, _, hpair, hgap⟩ := softLabDenominator A c (a • p) (a • q) hconA hm hsmall hw
  simp only [signedLegs_smul a ha.le, squareMass_smul] at hpair
  refine ⟨fun B hB hz => hpair B hB (by rw [hz, mul_zero]), ?_⟩
  have hz : z₀ * a ≤ markedZ c (a • p) := by
    change c.vertex * δ * a ≤ c.vertex * m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmass (vertex_pos c).le
  have hlog : ℓ ≤ N := by
    have he := Real.log_le_log (mul_pos hz₀ ha) hz
    rw [Real.log_mul hz₀.ne' ha.ne'] at he
    change 1 + Real.log (1 / markedZ c (a • p)) ≤ L * (1 + |Real.log a|)
    rw [one_div, Real.log_inv]
    dsimp only [L]
    nlinarith only [he, neg_le_abs (Real.log z₀), neg_le_abs (Real.log a),
      mul_nonneg (abs_nonneg (Real.log z₀)) (abs_nonneg (Real.log a))]
  have hnorm : ‖(a • q) 2‖ ≤ a * (K * a ^ 5) := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left hsoft ha.le
  have hden : δ ^ 3 * a ^ 7 ≤ m ^ 2 * ρ := by
    calc
      _ = (δ * a) ^ 2 * (δ * a ^ 5) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hd.le ha.le) hmass 2)
        hfraction (mul_nonneg hd.le (pow_nonneg ha.le 5)) (sq_nonneg m)
  have hnum : 16 * ‖(a • q) 2‖ * ℓ ≤ 16 * (a * (K * a ^ 5)) * N := by
    exact (mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num)) hN)
  have hbound : 16 * ‖(a • q) 2‖ * ℓ / (m ^ 2 * ρ) ≤
      16 * (a * (K * a ^ 5)) * N / (δ ^ 3 * a ^ 7) :=
    (div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg m) hρ.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  intro i hi
  let d := (signedLegs p q i).1 - ⟪(signedLegs p q i).2, unitDirection (q 2)⟫_ℝ
  have hg : |(a * d)⁻¹| ≤ 16 * ‖(a • q) 2‖ * ℓ / (m ^ 2 * ρ) := by
    simpa only [signedLegs_smul a ha.le, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, unitDirection_pos_smul a ha, real_inner_smul_left, ← mul_sub, d] using hgap i hi
  change |d⁻¹| ≤ C * (1 + |Real.log a|)
  calc
    |d⁻¹| = a * |(a * d)⁻¹| := by
      rw [mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr ha.le), ← mul_assoc, mul_inv_cancel₀ ha.ne',
        one_mul]
    _ ≤ a * (16 * (a * (K * a ^ 5)) * N / (δ ^ 3 * a ^ 7)) :=
      mul_le_mul_of_nonneg_left (hg.trans hbound) ha.le
    _ = C * (1 + |Real.log a|) := by
      dsimp only [C, N]
      field_simp [hd.ne', ha.ne']

end QG.Scalar.Scattering
