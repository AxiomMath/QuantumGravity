import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornKernel
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornSeries

/-! The isolated squared-norm secant on the weighted angular carrier. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem abs_re_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : |(⟪x,y⟫_ℂ).re| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- A quantified secant estimate for the squared norm. The two vector
estimates concern the linearized difference and the error at each endpoint. -/
theorem norm_sq_secant_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y base direction : H) (d : ℝ) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2 - (2 * (⟪base,direction⟫_ℂ).re) * d| ≤
      (‖x‖ + ‖y‖) * ‖x - y - d • direction‖ +
        (‖x - base‖ + ‖y - base‖) * (|d| * ‖direction‖) := by
  have hre (x y : H) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := by
    rw [← inner_conj_symm]
    rfl
  have hx (x : H) : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (x := x)).symm
  have hd (x : H) : (⟪x,d • direction⟫_ℂ).re = d * (⟪x,direction⟫_ℂ).re := by
    rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
  have he :
      ‖x‖ ^ 2 - ‖y‖ ^ 2 - (2 * (⟪base,direction⟫_ℂ).re) * d =
        (⟪x + y, x - y - d • direction⟫_ℂ).re +
          (⟪(x - base) + (y - base), d • direction⟫_ℂ).re := by
    simp only [inner_sub_right, inner_add_left, Complex.add_re, Complex.sub_re,
      hx, hre x y, hd, inner_sub_left]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_re_inner_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  · refine (abs_re_inner_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

/-- The weighted Hilbert-space secant proves the contract used by the
physical Picard argument once the Born pairing and the two small bounds
are supplied. The estimates are uniform over the full weighted ball. -/
theorem mixedAdjustmentIsolatedDefect_secant_of_born (A : CollisionData) (c : Constants)
    {T : ℝ} (base direction : Lp ℂ 2 (angularPhase.prod angularPhase))
    (hborn : 2 * (⟪base,direction⟫_ℂ).re = physicalMixedAdjustmentSlope A)
    {C E ε : ℝ} (hC : 0 ≤ C)
    (hsmall : (2 * C) * E + (2 * ε) * ‖direction‖ ≤ physicalMixedAdjustmentSlope A / 4)
    (hbound : ∀ (r : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < T →
      ‖mixedAdjustmentIsolated A c r t‖ ≤ C ∧
      ‖mixedAdjustmentIsolated A c r t - base‖ ≤ ε)
    (hdelta : ∀ (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < T →
      let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
      ‖mixedAdjustmentIsolated A c r t - mixedAdjustmentIsolated A c s t - d • direction‖ ≤
        E * |d|) :
    ∀ (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < T →
      |mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t -
        physicalMixedAdjustmentSlope A * (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s := by
  intro r s t ht
  let x := mixedAdjustmentIsolated A c r t
  let y := mixedAdjustmentIsolated A c s t
  let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
  have hcancel : mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t =
      ‖x‖ ^ 2 - ‖y‖ ^ 2 := by unfold mixedAdjustmentIsolatedDefect x y; ring
  rw [hcancel]
  conv_lhs => rw [← hborn]
  refine (norm_sq_secant_le x y base direction d).trans ?_
  have hr := hbound r t ht
  have hs := hbound s t ht
  have hde := hdelta r s t ht
  change ‖x - y - d • direction‖ ≤ E * |d| at hde
  calc
    _ ≤ (2 * C) * (E * |d|) + (2 * ε) * (|d| * ‖direction‖) := by
      have hxy : ‖x‖ + ‖y‖ ≤ 2 * C := (add_le_add hr.1 hs.1).trans_eq (by ring)
      have hxy' : ‖x - base‖ + ‖y - base‖ ≤ 2 * ε :=
        (add_le_add hr.2 hs.2).trans_eq (by ring)
      exact add_le_add (mul_le_mul hxy hde (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right hxy' (by positivity))
    _ = ((2 * C) * E + (2 * ε) * ‖direction‖) * |d| := by ring
    _ ≤ (physicalMixedAdjustmentSlope A / 4) * |d| :=
      mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
    _ ≤ (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s := by
      rw [show (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s =
        (physicalMixedAdjustmentSlope A / 4) * (mixedProfileWeight t * dist r s) by ring]
      exact mul_le_mul_of_nonneg_left (by simpa only [d, mul_comm] using
          (mixedAdjustmentProfile_sub_le r s t))
        (div_nonneg (physicalMixedAdjustmentSlope_pos A).le (by norm_num))

end QG.Scalar.Scattering
