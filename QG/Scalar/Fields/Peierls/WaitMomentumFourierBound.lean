import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! The angular Fourier infrared bound for a momentum flux and remainder. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel
open private localInvNorm localInvNorm_memLp from QG.Scalar.Geometry.Dirichlet.Fourier

/-- In three spatial dimensions an angular Fourier momentum which is a
derivative sum of (L^2) currents plus a bounded remainder has finite
homogeneous (H^{-1}) weight. The unweighted momentum controls frequencies with norm at least one. -/
theorem momentumFourier_memLp_invNorm {P R : Space3 → ℂ} {F : Axis → Space3 → ℂ}
    (hP : MemLp P 2 volume) (hF : ∀ i, MemLp (F i) 2 volume) {C : ℝ}
    (hR : ∀ᵐ k : Space3 ∂volume, ‖R k‖ ≤ C)
    (h : ∀ᵐ k : Space3 ∂volume,
      P k = (∑ i : Axis, Complex.I * (k i : ℂ) * F i k) + R k) :
    MemLp (fun k => (‖k‖⁻¹ : ℝ) • P k) 2 volume := by
  have hCtl : MemLp (fun k => (∑ i : Axis, ‖F i k‖) + C * localInvNorm k + ‖P k‖) 2 volume :=
    ((memLp_finsetSum _ fun i _ => (hF i).norm).add (localInvNorm_memLp.const_mul C)).add hP.norm
  refine hCtl.mono' (measurable_norm.inv.aestronglyMeasurable.smul hP.aestronglyMeasurable) ?_
  filter_upwards [h,hR] with k hk hkR
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases hsmall : ‖k‖ < 1
  · have hInv : 0 ≤ ‖k‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hComp (i : Axis) : ‖k‖⁻¹ * ‖Complex.I * (k i : ℂ) * F i k‖ ≤ ‖F i k‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, ← mul_assoc]
      apply mul_le_of_le_one_left (norm_nonneg _)
      by_cases hzero : k = 0
      · simp [hzero]
      · exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le k i) hInv).trans_eq
          (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzero))
    calc
      _ ≤ ‖k‖⁻¹ * ((∑ i : Axis, ‖Complex.I * (k i : ℂ) * F i k‖) + ‖R k‖) :=
        mul_le_mul_of_nonneg_left (hk ▸ (norm_add_le _ _).trans
          (add_le_add_left (norm_sum_le _ _) _)) hInv
      _ ≤ (∑ i : Axis, ‖F i k‖) + C * localInvNorm k := by
        simp only [localInvNorm, hsmall, ite_true, mul_add, Finset.mul_sum]
        exact add_le_add (Finset.sum_le_sum fun i _ => hComp i)
          ((mul_le_mul_of_nonneg_left hkR hInv).trans_eq (mul_comm _ _))
      _ ≤ _ := le_add_of_nonneg_right (norm_nonneg _)
  · have hinv : ‖k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_gt hsmall)
    rw [localInvNorm, ite_eq_right hsmall, mul_zero, add_zero]
    calc
      _ ≤ ‖P k‖ := mul_le_of_le_one_left (norm_nonneg _) hinv
      _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => norm_nonneg _)

end QG.Scalar.Fields
