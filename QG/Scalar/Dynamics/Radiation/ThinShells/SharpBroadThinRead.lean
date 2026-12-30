import QG.Scalar.Fields.Newton.Activation.NewtonOrderedValue
import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

/-! An ordered center bound on the active mass profile. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering Canonical.CellRegion

set_option autoImplicit false

/-- The upper edge of the active mass support bounds all five unweighted
readings and hence their recombined center. -/
theorem broad_thin_read {c : Constants} {a L r : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 < r)
    {f : Amp} (hf : Amplitude (toEnergy c f))
    (hMass : movingOrderedWaitTaylorMassProfile c a (L/r * normAmp (toEnergy c f)^2) ≠ 0)
    (F : Profiles) (j : ℕ) (q h : ℝ) :
    ‖newtonOrderedCenter c F j q r h f L‖ ≤ 16*a := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hUpper := (movingOrderedWaitTaylorMassProfile_support c ha hMass).2
  let w := newtonOrderedLeg c F j q r h
  let p := fun i => newtonReading f L r (w i)
  have hp : ‖p‖ ≤ (7 / 4) * a := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    calc
      |p i| ≤ L / r * (1 / c.mass) * normAmp (toEnergy c f) ^ 2 :=
        newton_reading_bound hf hL hr (newtonOrderedLeg_measurable c F j q r h i)
          (abs_newtonOrderedLeg_le c F j q r h i)
      _ = (L / r * normAmp (toEnergy c f) ^ 2) / c.mass := by ring
      _ ≤ (7 / 4) * a := by
        apply (div_le_iff₀ hm).mpr
        calc
          _ ≤ (7 / 4) * (c.mass * a) := hUpper.le
          _ = _ := by ring
  have hPoint := newtonOrderedPoint_lipschitz p 0
  rw [newtonOrderedPoint_zero, sub_zero, sub_zero] at hPoint
  exact hPoint.trans (by linarith only [ha, hp])

end QG.Scalar.Dynamics.Radiation
