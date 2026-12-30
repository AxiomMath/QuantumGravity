import Mathlib.Analysis.SpecificLimits.Basic
import QG.Scalar.Measurements.Stations.Rays.StationPolarDifference

/-! Orthogonality and a lower bound for sums of the two projections on a positive band. -/

noncomputable section

open scoped ClosedSubmodule InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The image of the positive band under `R` is real orthogonal to the band.
The sum `P u + Q v` controls `u + v` uniformly on that band. -/
theorem stationPolarBand {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ClosedSubmodule ℝ E)
    (S : E →L[ℂ] E) (hS : IsSelfAdjoint S)
    (hs : ∀ x, S x = K.toSubmodule.starProjection x - K.symplComp.toSubmodule.starProjection x)
    (U : Submodule ℂ E) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hU : ∀ x ∈ U, S x ∈ U)
    (hLow : ∀ x ∈ U, ‖x - S x‖ ≤ (1 - c) * ‖x‖)
    (hHigh : ∀ x ∈ U, ‖S x‖ ≤ (1 - c) * ‖x‖) :
    let P := K.toSubmodule.starProjection
    let Q := K.symplComp.toSubmodule.starProjection
    let R := P + Q - 1
    (∀ x ∈ U, ∀ y ∈ U, ⟪R x, y⟫_ℝ = 0) ∧
      ∀ u ∈ U, ∀ v ∈ U, c * ‖u + v‖ ≤ 2 * ‖P u + Q v‖ := by
  intro P Q R
  obtain ⟨T, hT, -, -, -, -, -, hTR, hRR, hR⟩ := stationPolarDifference K
  have hTS : T = S := ContinuousLinearMap.ext fun x => (hT x).trans (hs x).symm
  subst T
  change ∀ x, S (R x) = -R (S x) at hTR
  change ∀ x, R (R x) = x - S (S x) at hRR
  change ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ at hR
  let d : ℝ := 1 - c
  have hd : 0 ≤ d := sub_nonneg.mpr hc'
  have hdLt : d < 1 := sub_lt_self 1 hc
  have hSSym (x y : E) : ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ :=
    congrArg Complex.re (hS.isSymmetric.apply_clm x y)
  have hInnerStep (x y : E) :
      2 * ⟪R x, y⟫_ℝ = ⟪R (x - S x), y⟫_ℝ + ⟪R x, y - S y⟫_ℝ := by
    have hAnti : R (S x) = -S (R x) := by rw [hTR, neg_neg]
    rw [map_sub, inner_sub_left, inner_sub_right, hAnti, inner_neg_left, hSSym]
    ring
  have hDecay (n : ℕ) : ∀ x ∈ U, ∀ y ∈ U,
      |⟪R x, y⟫_ℝ| ≤ ‖R‖ * d ^ n * ‖x‖ * ‖y‖ := by
    induction n with
    | zero =>
      intro x _ y _
      rw [pow_zero, mul_one]
      exact (abs_real_inner_le_norm (R x) y).trans
        (mul_le_mul_of_nonneg_right (R.le_opNorm x) (norm_nonneg y))
    | succ n ih =>
      intro x hx y hy
      have hLeft := ih (x - S x) (U.sub_mem hx (hU x hx)) y hy
      have hRight := ih x hx (y - S y) (U.sub_mem hy (hU y hy))
      have hLeftBound : ‖R‖ * d ^ n * ‖x - S x‖ * ‖y‖ ≤
          ‖R‖ * d ^ n * (d * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLow x hx) (by positivity)) (norm_nonneg y)
      have hRightBound : ‖R‖ * d ^ n * ‖x‖ * ‖y - S y‖ ≤
          ‖R‖ * d ^ n * ‖x‖ * (d * ‖y‖) :=
        mul_le_mul_of_nonneg_left (hLow y hy) (by positivity)
      have hTwice : 2 * |⟪R x, y⟫_ℝ| ≤ 2 * (‖R‖ * d ^ (n + 1) * ‖x‖ * ‖y‖) := calc
        _ = |⟪R (x - S x), y⟫_ℝ + ⟪R x, y - S y⟫_ℝ| := by
          rw [← hInnerStep, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ |⟪R (x - S x), y⟫_ℝ| + |⟪R x, y - S y⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖R‖ * d ^ n * (d * ‖x‖) * ‖y‖ + ‖R‖ * d ^ n * ‖x‖ * (d * ‖y‖) :=
          add_le_add (hLeft.trans hLeftBound) (hRight.trans hRightBound)
        _ = _ := by rw [pow_succ]; ring
      linarith only [hTwice]
  have hZero (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) : ⟪R x, y⟫_ℝ = 0 := by
    have hLimit : Filter.Tendsto (fun n : ℕ => ‖R‖ * d ^ n * ‖x‖ * ‖y‖)
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (((tendsto_pow_atTop_nhds_zero_of_lt_one hd hdLt).const_mul ‖R‖).mul_const ‖x‖).mul_const ‖y‖
    have hAbs : |⟪R x, y⟫_ℝ| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit fun n => hDecay n x hx y hy
    exact abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _))
  have hEnergy (b : E) : ‖S b‖ ^ 2 + ‖R b‖ ^ 2 = ‖b‖ ^ 2 := calc
    _ = ⟪S (S b), b⟫_ℝ + ⟪R (R b), b⟫_ℝ := by
      rw [hSSym, hR, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    _ = _ := by rw [← inner_add_left, hRR, add_sub_cancel, real_inner_self_eq_norm_sq]
  have hRLower (b : E) (hb : b ∈ U) : c * ‖b‖ ≤ ‖R b‖ := by
    have hCoeffs : c ^ 2 + d ^ 2 ≤ 1 := by
      change c ^ 2 + (1 - c) ^ 2 ≤ 1
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hc')]
    have hScaled := mul_le_mul_of_nonneg_right hCoeffs (sq_nonneg ‖b‖)
    have hSSq := (sq_le_sq₀ (norm_nonneg (S b)) (mul_nonneg hd (norm_nonneg b))).mpr (hHigh b hb)
    apply (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg b)) (norm_nonneg (R b))).mp
    rw [mul_pow] at hSSq ⊢
    rw [add_mul, one_mul] at hScaled
    linarith only [hScaled, hSSq, hEnergy b]
  refine ⟨hZero, ?_⟩
  intro u hu v hv
  let b := u + v
  let a := b + S (u - v)
  have hb : b ∈ U := U.add_mem hu hv
  have ha : a ∈ U := U.add_mem hb (hU _ (U.sub_mem hu hv))
  have hOrth : ⟪a, R b⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hZero b hb a ha
  have hDecomp : a + R b = (2 : ℝ) • (P u + Q v) := by
    have hDiff (x : E) : S x = P x - Q x := hs x
    change (u + v) + S (u - v) + (P + Q - 1) (u + v) = _
    rw [two_smul, map_sub, hDiff u, hDiff v]
    simp only [sub_apply, add_apply, one_apply_eq_self, map_add]
    abel
  have hNorm : ‖R b‖ ≤ ‖a + R b‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, hOrth, mul_zero, add_zero]
    exact le_add_of_nonneg_left (sq_nonneg ‖a‖)
  calc
    c * ‖u + v‖ = c * ‖b‖ := rfl
    _ ≤ ‖a + R b‖ := (hRLower b hb).trans hNorm
    _ = 2 * ‖P u + Q v‖ := by
      rw [hDecomp, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

end QG.Scalar.Measurements.Stations
