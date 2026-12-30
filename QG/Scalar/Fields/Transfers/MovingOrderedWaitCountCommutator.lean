import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountShift
import Mathlib.Algebra.Ring.GeomSum

/-! A signed row costs one fewer occupation power in the unscaled commutator. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

variable {H : Hilbert}

/-- The defect has an extra inverse number power on the right. Undoing the
left inverse power thus leaves only order (m-1) on the input. -/
theorem trial_shift_number_commutator (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {b : ℝ} (hb : 0 ≤ b) (hSupport : T * (S.fock h).number.P (Ici b) = T) (m : ℕ) :
    let N := (S.fock h).number
    let G := graphInverse N
    let P := N.P (Ici b)
    let R := (d : ℂ) • (P*G 1)
    let C := T * (∑ k ∈ Finset.range m, (1+R)^k) * ((d : ℂ) • P)
    T * G m - G m * T = G m * C * G 1 ∧
      (|(d : ℝ)| / (1+b) ≤ 1 → ‖C‖ ≤ ((2 : ℝ)^m-1)*‖T‖* |(d : ℝ)|) := by
  intro N G P R C
  let Q := ∑ k ∈ Finset.range m, (1+R)^k
  have hQ : Q*R = (1+R)^m-1 := by
    simpa only [add_sub_cancel_left] using geom_sum_mul (1+R) m
  constructor
  · have h := (trial_shift_number_conjugation S h T d hT hb hSupport m).1
    change T * G m = G m * (T * (1+R)^m) at h
    have hR' : R = ((d : ℂ) • P) * G 1 := (smul_mul_assoc _ _ _).symm
    calc
      _ = G m * (T * ((1+R)^m-1)) := by rw [h, mul_sub, mul_one, mul_sub]
      _ = G m * (T * (Q * (((d : ℂ) • P) * G 1))) := by
        rw [← hQ]
        exact congrArg (fun A => G m * (T * (Q * A))) hR'
      _ = _ := by simp only [C, Q, mul_assoc]
  · intro hSmall
    have hR : ‖R‖ ≤ 1 :=
      (trial_shift_number_conjugation S h T d hT hb hSupport m).2.trans hSmall
    have hP : ‖P‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      change ‖(fromSpectral N).P (Ici b) v‖ ≤ 1*‖v‖
      simpa only [one_mul] using (fromSpectral N).toEvents.contract measurableSet_Ici v
    have hOne : ‖(1 : Op H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hTwo : ‖1+R‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have hQNorm : ‖Q‖ ≤ (2 : ℝ)^m-1 := by
      calc
        _ ≤ ∑ k ∈ Finset.range m, ‖(1+R)^k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range m, (2 : ℝ)^k := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : k = 0
          · simpa only [hk, pow_zero] using hOne
          · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hk)).trans
              (pow_le_pow_left₀ (norm_nonneg _) hTwo _)
        _ = _ := by simpa only [show (2 : ℝ)-1 = 1 by norm_num, mul_one] using geom_sum_mul (2 : ℝ) m
    have hCast : ‖(d : ℂ)‖ = |(d : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    change ‖T*Q*((d : ℂ) • P)‖ ≤ _
    have hK : 0 ≤ (2 : ℝ)^m-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    calc
      _ ≤ (‖T‖*‖Q‖)*(|(d : ℝ)| * ‖P‖) := by
        rw [← hCast, ← norm_smul (d : ℂ) P]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖T‖*((2 : ℝ)^m-1))*(|(d : ℝ)| * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQNorm (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hP (abs_nonneg _)) (by positivity) (mul_nonneg (norm_nonneg _) hK)
      _ = _ := by ring

end QG.Scalar.Fields
