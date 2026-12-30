import QG.Scalar.BlackHoles.Binding.Vacancies.ShotCertificate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.Calibration

/-! The calibrated radius and the thermal data at the same shooting root. -/

noncomputable section

namespace QG.Scalar.Binding

open QG.ScalarModel QG.ScalarModel.BH

theorem least_shooting_parameter_exists :
    ∃ b, IsLeast {b | b ∈ PhaseInterval ∧ shoots b} b :=
  exists_least_shooting_parameter shotResidual_left_neg.le shotResidual_right_pos.le

/-- The least positive-trajectory root in the prescribed interval, with the
radius from the normalized end integral. -/
def radius : BH.Radius where
  b := Classical.choose least_shooting_parameter_exists
  shot := Classical.choose_spec least_shooting_parameter_exists
  limit := dagger_bounds (Classical.choose_spec least_shooting_parameter_exists).1.1

theorem radius_interior : radius.b ∈ Set.Ioo (0.5364 : ℝ) 0.5366 := by
  have hr := (shoots_iff_shotResidual_eq_zero radius.shot.1.1).mp radius.shot.1.2
  exact ⟨lt_of_le_of_ne radius.shot.1.1.1 (fun h => shotResidual_left_neg.ne (h ▸ hr)),
    lt_of_le_of_ne radius.shot.1.1.2 (fun h => shotResidual_right_pos.ne' (h ▸ hr))⟩

/-- Consumers share these exact indices in the collapse, counting and clock tests. -/
def radiusCalibration : Body.Calibration radius := calibration radius

theorem radius_contacts :
    Body.calibrationTest radiusCalibration ∧ Body.twoPrices radiusCalibration ∧
      ShellFractionBounds radius :=
  contacts radiusCalibration

end QG.Scalar.Binding
