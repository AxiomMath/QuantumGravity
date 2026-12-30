import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelIntegralPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterIntegral
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterLinePrice

/-! Spectral graph prices of translated Schwartz Fourier integrals. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

/-- The polynomial Fourier moment controlling the fixed-order price. -/
def meterFourierPrice (f : SchwartzMap MeterFourierSpace ℂ) (d : ℕ) : ℝ :=
  (1 + 2 * Real.pi) ^ (10 * d) *
    ∫ ξ : MeterFourierSpace, (1 + ‖ξ‖) ^ (10 * d) * ‖(𝓕 f) ξ‖

theorem meterFourierPrice_nonneg (f : SchwartzMap MeterFourierSpace ℂ) (d : ℕ) :
    0 ≤ meterFourierPrice f d := by
  unfold meterFourierPrice
  refine mul_nonneg (by positivity) (integral_nonneg fun ξ => ?_)
  positivity

/-- The translated profile costs its untranslated moment times the product
of the ten single-axis price constants. -/
theorem meterFourier_rowPrice {H : Hilbert}
    (E : Spectrum H) (hE : E.nonnegative) (m d : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (M : Spectral H Values) (Q : Fin 10 → Spectrum H)
    (hAxes : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (Q i).P s)
    (U : Fin 10 → ℝ → Unitary H H) (hStone : ∀ i, Stone (Q i) (U i))
    (hLine : ∀ i a, RowPrice E m m (C * (1 + |a|) ^ d) (unitaryOp (U i a)))
    (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) (T : Op H)
    (hT : ∀ v, T v = ∫ ξ : MeterFourierSpace,
      meterFourierCoeff f z ξ • M.bounded (gaussChar (meterFrequency ξ)) v) :
    RowPrice E m m (meterFourierPrice f d * C ^ 10) T := by
  obtain ⟨hMoment, hMomentEq⟩ := meterFourierCoeff_weighted f z (10 * d)
  have hIntegrand (ξ : MeterFourierSpace) :
      ‖meterFourierCoeff f z ξ‖ * (C ^ 10 * meterLineWeight d ξ) =
        (C ^ 10 * (1 + 2 * Real.pi) ^ (10 * d)) *
          ((1 + ‖ξ‖) ^ (10 * d) * ‖meterFourierCoeff f z ξ‖) := by
    unfold meterLineWeight
    ring
  have hPrice := RowPrice.integral (E := E) (n := m) (m := m) volume
    (meterFourierCoeff f z) (fun ξ => M.bounded (gaussChar (meterFrequency ξ))) T
    (fun ξ => C ^ 10 * meterLineWeight d ξ) hT
    (meterFourier_integrable M (meterFourierCoeff_integrable f z))
    (by simpa only [hIntegrand] using hMoment.const_mul (C ^ 10 * (1 + 2 * Real.pi) ^ (10 * d)))
    (Eventually.of_forall (meterCharacter_line_price E hE m d hC M Q hAxes U hStone hLine))
  simp_rw [hIntegrand] at hPrice
  rw [integral_const_mul, hMomentEq] at hPrice
  convert hPrice using 1
  unfold meterFourierPrice
  ring

end QG.Scalar.Measurements.Laboratory
