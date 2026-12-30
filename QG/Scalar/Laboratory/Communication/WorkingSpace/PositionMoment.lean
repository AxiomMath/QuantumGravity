import QG.Scalar.Laboratory.Dials.LabRotationPacket

/-! The second moment of the original forty-leg position measure. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open QG.Scalar.Laboratory.LabTriangle.PositionPacket
open private position_secondMoment from QG.Scalar.Laboratory.Dials.LabRotationPacket

theorem packet_position_secondMoment (E : Envelopes) (j : ℕ) :
    Integrable (fun X => ‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2) ∧
      (∫ X, ‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2) ≤ E.ξ ^ 2 * momentBound E 2 :=
  position_secondMoment E j

theorem packet_density_lintegral (E : Envelopes) (j : ℕ) :
    (∫⁻ X, ENNReal.ofReal (‖packet E j X‖ ^ 2)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (density_integrable E j)
    (ae_of_all _ fun X => sq_nonneg ‖packet E j X‖), normalized E j, ENNReal.ofReal_one]

theorem packet_position_lintegral_le (E : Envelopes) (j : ℕ) :
    (∫⁻ X, ENNReal.ofReal (‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2)) ≤
      ENNReal.ofReal (E.ξ ^ 2 * momentBound E 2) := by
  obtain ⟨h, hle⟩ := packet_position_secondMoment E j
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun X => by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

end QG.Scalar.Measurements.Laboratory
