import QG.Scalar.Fields.Returns.Closing.RareReturnWickKernel
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-! Two-leg momentum estimates after localization in the comoving annulus. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private firstLeg_mem_bound from QG.Boson.PlaneSquare
open private firstLeg_apply from QG.Boson.Removal.Spin
open private ballMajorant ballMajorant_mem ballMajorant_sq from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-- Direct weighted pair cost when both retained legs have a lower and an
upper radial bound. The radius appears only in the displayed powers. -/
theorem rareReturn_weighted_firstLeg_bound (m : ℕ) (a : Component)
    {r R J : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    {K : Shell 3 → ℂ} (hMeas : Measurable K) (hK : ∀ k, ‖K k‖ ≤ J)
    (hSupport : ∀ k, K k ≠ 0 → (r ≤ ‖k 1‖ ∧ ‖k 1‖ ≤ R) ∧ (r ≤ ‖k 2‖ ∧ ‖k 2‖ ≤ R))
    {f : Amp} (hf : Amplitude f) :
    let D := (1 + R) ^ m * (1 + r ^ (-1/2 : ℝ))
    let F := firstLeg a K f
    MemLp F 2 volume ∧ MemLp (costPlane m F) 2 volume ∧
      (∫ p, ‖costPlane m F p‖ ^ 2) ≤ (J * D^2)^2 * ((4 * Real.pi / 3) * (R+1)^3) * normAmp f ^ 2 := by
  let d (k : Space3) := (1 + ‖k‖) ^ m * removalWeight k
  let D := (1 + R) ^ m * (1 + r ^ (-1/2 : ℝ))
  have hdMeas : Measurable d := (measurable_const.add continuous_norm.measurable).pow_const m
    |>.mul measurable_removalWeight
  have hd (k : Space3) : 0 ≤ d k := mul_nonneg (by positivity) (removalWeight_nonneg _)
  have hD (k : Space3) (hk : r ≤ ‖k‖ ∧ ‖k‖ ≤ R) : d k ≤ D := by
    have hPoly : (1 + ‖k‖)^m ≤ (1 + R)^m :=
      pow_le_pow_left₀ (by positivity) (add_le_add_right hk.2 1) m
    have hRemoval : removalWeight k ≤ 1 + r ^ (-1/2 : ℝ) :=
      add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hk.1 (by norm_num : (-1/2 : ℝ) ≤ 0)) 1
    exact mul_le_mul hPoly hRemoval (removalWeight_nonneg _) (by positivity)
  let KW (k : Shell 3) := K k * ((d (k 1)) : ℂ) * ((d (k 2)) : ℂ)
  have hKW : Measurable KW := (hMeas.mul (hdMeas.comp (measurable_pi_apply 1)).complex_ofReal).mul
    (hdMeas.comp (measurable_pi_apply 2)).complex_ofReal
  have hMajorant (k : Shell 3) : ‖KW k‖ ≤ ballMajorant (J * D^2) (R+1) (k 1) := by
    by_cases hk : K k = 0
    · simp only [KW, hk, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have hs := hSupport k hk
    have hBall : k 1 ∈ Metric.ball 0 (R+1) := mem_ball_zero_iff.mpr (hs.1.2.trans_lt (lt_add_one R))
    simp only [KW, ballMajorant, Set.indicator_of_mem hBall, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hd _), mul_assoc, pow_two]
    exact mul_le_mul (hK k) (mul_le_mul (hD _ hs.1) (hD _ hs.2) (hd _) (by positivity))
      (mul_nonneg (hd _) (hd _)) hJ
  have he : costPlane m (firstLeg a K f) = firstLeg a KW f := by
    funext p
    rw [costPlane, firstLeg_apply, firstLeg_apply]
    change K ![-p.1-p.2,p.1,p.2] * f (-p.1-p.2) a * (d p.1 : ℂ) * (d p.2 : ℂ) =
      K ![-p.1-p.2,p.1,p.2] * (d p.1 : ℂ) * (d p.2 : ℂ) * f (-p.1-p.2) a
    ring
  obtain ⟨hw, hNorm⟩ := firstLeg_mem_bound a hKW (ballMajorant_mem _ _) hMajorant hf
  change MemLp (firstLeg a K f) 2 volume ∧ MemLp (costPlane m (firstLeg a K f)) 2 volume ∧ _
  have hCost : MemLp (costPlane m (firstLeg a K f)) 2 volume := he ▸ hw
  have hUnweighted : MemLp (firstLeg a K f) 2 volume := by
    apply hCost.norm.mono' (firstLeg_meas a hMeas hf)
    apply ae_of_all
    intro p
    have hd1 (k : Space3) : 1 ≤ d k := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))
    change ‖firstLeg a K f p‖ ≤ ‖firstLeg a K f p * (d p.1 : ℂ) * (d p.2 : ℂ)‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd _), mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (hd1 _) (hd1 _))
  refine ⟨hUnweighted, hCost, ?_⟩
  rw [he]
  refine hNorm.trans ?_
  rw [ballMajorant_sq _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (component_sq_le a hf) (by positivity [Real.pi_pos])

end QG.Scalar.Fields
