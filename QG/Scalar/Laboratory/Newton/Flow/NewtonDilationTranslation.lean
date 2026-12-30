import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation
import QG.Scalar.Geometry.Dirichlet.PositionOrbit

/-! Spatial translation through the positive physical dilation. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open _root_.QG.Scalar.Geometry (X_translate dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

set_option autoImplicit false

/-- Dilation multiplies the translation parameter by its scale. -/
theorem newton_dilated_energy_translate (s : ℝ) (v : Space3) (y : Amp) :
    dilatedEnergy s (DS.translate v y) = DS.translate (s • v) (dilatedEnergy s y) := by
  funext k i
  simp only [dilatedEnergy, DS.translate, real_inner_smul_left, real_inner_smul_right,
    Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The same covariance holds on the order-two free phase. -/
theorem newton_phase_dilation_translate {s : ℝ} (hs : 0 < s) {y : Amp} (hy : X 2 y) (v : Space3) :
    newtonPhaseDilation hs (trialStrongPoint (X_translate hy v)) =
      trialStrongPoint (X_translate (dilatedEnergy_X_of_pos hs hy).1 (s • v)) := by
  rw [newtonPhaseDilation_apply]
  exact Subtype.ext (congrArg (coordinates 2) (newton_dilated_energy_translate s v y))

end QG.Scalar.Laboratory
