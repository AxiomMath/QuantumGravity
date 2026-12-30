import QG.Spectral.Compact

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The second graph of a self-adjoint generator controls the first graph
when the second bound contains the first output norm linearly. -/
theorem response_square_absorb {H : Hilbert} (G : Spectrum H) {v z z' : H.E}
    {C K a Y : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hY : ‖v‖ ≤ Y)
    (hz : Graph G.operator v z) (hz' : Graph G.operator z z')
    (h : ‖z'‖ ≤ C * a * (‖z‖ + K * a * Y)) : ‖z‖ ≤ (1 + C * (1 + K)) * a * Y := by
  have hY₀ := (norm_nonneg v).trans hY
  have hPrice : 0 ≤ a * Y := mul_nonneg ha hY₀
  rw [show (1 + C * (1 + K)) * a * Y = a * Y + C * (1 + K) * a * Y by ring]
  by_cases hSmall : ‖z‖ ≤ a * Y
  · exact hSmall.trans (le_add_of_nonneg_right (by positivity))
  · have hLarge := lt_of_not_ge hSmall
    have hPos := hPrice.trans_lt hLarge
    have hPair := symmetricPair (symmetricOfSelfAdjoint (G.real id measurable_id)) hz hz'
    have hSquare : ‖z‖ ^ 2 ≤ ‖v‖ * ‖z'‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hPair]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hLinear : ‖z‖ + K * a * Y ≤ (1 + K) * ‖z‖ := by
      rw [mul_assoc K, add_mul, one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hLarge.le hK)
    have hProduct : ‖z‖ ^ 2 ≤ (C * (1 + K) * a * Y) * ‖z‖ := calc
      _ ≤ Y * ‖z'‖ := hSquare.trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
      _ ≤ Y * (C * a * ((1 + K) * ‖z‖)) := mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_left hLinear (mul_nonneg hC ha))) hY₀
      _ = _ := by ring
    have hBound : ‖z‖ ≤ C * (1 + K) * a * Y :=
      le_of_mul_le_mul_right (by simpa only [pow_two] using hProduct) hPos
    exact hBound.trans (le_add_of_nonneg_left hPrice)

end QG.Scalar.Fields
