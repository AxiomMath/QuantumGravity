import QG.Scalar.Laboratory.Communication.Probes.CutPrice

/-! Cut prices for bounded real combinations of the four time-pair rows. -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.AppliedStress

set_option autoImplicit false

theorem price_sum {c : Constants} {x : Realized c}
    {ρ B M K D : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 1 ≤ D)
    (a : Index → ℝ) (ha : (∑ k, |a k|) ≤ D)
    (C : ℕ → Index → fifth x →ₗ[ℂ] x.H.E)
    (price : ∀ k, CutPrice (x := x) ρ B M K (fun n => C n k)) :
    CutPrice (x := x) ρ (D*B) (D*M) (D*K) (fun n => ∑ k, a k • C n k) := by
  intro v
  choose z hlim hcut hwide henergy using fun k => price k v
  have hw : 0 ≤ weight x v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum (u : Index → x.H.E) {P : ℝ} (hP : 0 ≤ P) (hu : ∀ k, ‖u k‖ ≤ P) :
      ‖∑ k, a k • u k‖ ≤ D * P := calc
    _ ≤ ∑ k, ‖a k • u k‖ := norm_sum_le _ _
    _ ≤ ∑ k, |a k| * P := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hu k) (abs_nonneg _)
    _ = (∑ k, |a k|) * P := (Finset.sum_mul _ _ _).symm
    _ ≤ D * P := mul_le_mul_of_nonneg_right ha hP
  refine ⟨∑ k, a k • z k, ?_, ?_, ?_, ?_⟩
  · simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using
      (tendsto_finsetSum Finset.univ fun k _ => (hlim k).const_smul (a k))
  · intro n
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, mul_assoc] using
      hsum (fun k => C n k v) (mul_nonneg hM hw) (fun k => hcut k n)
  · intro hρ
    have hρ₁ : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hρ
    have hwidth : 0 ≤ ρ ^ (-3 : ℤ) := zpow_nonneg (zero_le_one.trans hρ₁) _
    have hlog : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg hρ₁)
    have hlog₀ : 0 ≤ (1 + Real.log ρ) ^ B := Real.rpow_nonneg (zero_le_one.trans hlog) _
    calc
      _ ≤ D * (B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * weight x v) :=
        hsum z (mul_nonneg (mul_nonneg (mul_nonneg hB hwidth) hlog₀) hw) (fun k => hwide k hρ)
      _ = D * B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * weight x v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog (le_mul_of_one_le_left hB hD))
          (mul_nonneg (mul_nonneg (zero_le_one.trans hD) hB) hwidth)) hw
  · intro y hy
    simpa only [mul_assoc] using hsum z (mul_nonneg hK (norm_nonneg y)) (fun k => henergy k y hy)

end QG.Scalar.Measurements.Laboratory
