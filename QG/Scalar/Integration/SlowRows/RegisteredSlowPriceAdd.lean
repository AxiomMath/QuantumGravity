import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice

/-! Add slow rows with a common annular count and possibly different log powers. -/

noncomputable section

open Set ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Recognition
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The summed row has the same cap and shift, the sum of the constants,
and the maximum of the logarithmic exponents. -/
theorem SlowPrice.add {k p q : ℕ} {N : Spectrum completedHilbert} {K L : Op completedHilbert}
    {C D : ℝ} (hK : SlowPrice k N K C p) (hL : SlowPrice k N L D q)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : SlowPrice k N (K + L) (C + D) (max p q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul, hK.cap, hL.cap]
  · intro m v hv
    rw [add_apply, map_add, hK.shift m v hv, hL.shift m v hv]
  · intro m hm v hv
    let f := (r k)⁻¹ * ((m : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * m)
    let b := 1 + Real.log (r k)
    have hr := radialDyad_pos k
    have hlog := Real.log_nonneg (radialDyad_one_le k)
    have hf : 0 ≤ f := by unfold f; positivity
    have hb : 1 ≤ b := by unfold b; linarith
    rw [add_apply]
    calc
      _ ≤ ‖K v‖ + ‖L v‖ := norm_add_le _ _
      _ ≤ (C * b ^ p + D * b ^ q) * f * ‖v‖ := by
        rw [add_mul, add_mul]
        exact add_le_add (hK.price m hm v hv) (hL.price m hm v hv)
      _ ≤ (C + D) * b ^ max p q * f * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ hf
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_left _ _)) hC)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_right _ _)) hD)

end QG.Scalar.Integration.RegisteredSplitting
