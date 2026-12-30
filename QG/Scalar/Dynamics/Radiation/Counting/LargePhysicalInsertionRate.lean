import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalInsertion

/-! Normalizing the reached particle error on the upper amplitude range. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel

/-- On the upper amplitude range both the upper expansion and its
free-endpoint lower alternative have a strict power saving. The latter
alone includes the free diagonal term priced with the incident graph. -/
theorem fittedTimeInsertion_upper_clock_price {L b raw G W : ℝ} (hL : 0 < L)
    (hUpper : L ^ (-(1/8 : ℝ)) < |b|) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hRaw : raw ≤ L⁻¹ * G) :
    (b ^ 2)⁻¹ * raw ≤ L ^ (-(3/4 : ℝ)) * G ∧
      (L * b ^ 2)⁻¹ * W + (b ^ 2)⁻¹ * raw ≤ L ^ (-(3/4 : ℝ)) * (W + G) := by
  have hInv := tangentClock_inverse_count_bound hL hUpper
  have hScale : (b ^ 2)⁻¹ * L⁻¹ = (L * b ^ 2)⁻¹ := by rw [mul_inv, mul_comm]
  have hRes : (b ^ 2)⁻¹ * raw ≤ L ^ (-(3/4 : ℝ)) * G := by
    calc
      _ ≤ (b ^ 2)⁻¹ * (L⁻¹ * G) := mul_le_mul_of_nonneg_left hRaw (inv_nonneg.mpr (sq_nonneg _))
      _ = (L * b ^ 2)⁻¹ * G := by rw [← mul_assoc, hScale]
      _ ≤ _ := mul_le_mul_of_nonneg_right hInv hG
  exact ⟨hRes, (add_le_add (mul_le_mul_of_nonneg_right hInv hW) hRes).trans_eq (mul_add ..).symm⟩

/-- The raw L⁻¹ particle expansion with subpower losses supplies the
upper normalized remainder rate, uniformly down to the amplitude cut. -/
theorem fittedTimeInsertion_upper_clock_subpower {l : Filter ℕ} {L b raw : ℕ → ℝ}
    (hL : Tendsto L l atTop)
    (hUpper : ∀ᶠ n in l, (L n) ^ (-(1/8 : ℝ)) < |b n|) (hRaw : subpower l L raw (-1)) :
    subpower l L (fun n => (b n ^ 2)⁻¹ * raw n) (-(3/4 : ℝ)) := by
  intro ε hε
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)), hUpper, hRaw ε hε] with n hn hUpper hRaw
  have hRaw' : |raw n| ≤ (L n)⁻¹ * (L n)^ε := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn]
    exact hRaw
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact (fittedTimeInsertion_upper_clock_price hn hUpper (Real.rpow_nonneg hn.le ε)
    (show 0 ≤ (0 : ℝ) from le_rfl) hRaw').1.trans_eq (Real.rpow_add hn _ _).symm

end QG.Scalar.Dynamics.Radiation
