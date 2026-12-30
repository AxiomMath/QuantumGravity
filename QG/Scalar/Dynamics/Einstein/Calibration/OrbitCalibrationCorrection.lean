import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskRiesz
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Masked quadratic corrections in the order-two energy amplitudes. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_add coordinates_smul x_smul)
open QG.Scalar.Geometry.Dirichlet (xWeight_sub)
open private trialEnergyConfiguration_weight
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The masked quadratic correction sends the commuting input to a conjugate configuration. -/
def orbitCorrection (c : Constants) (M : OrbitMask) (x : Amp) : Amp :=
  let u := trialStrongWhiteInput (coordinates 2 x)
  trialEnergyConfiguration (orbitMaskRiesz c M u u)

theorem orbit_correction_X (c : Constants) (M : OrbitMask) (x : Amp) :
    X 2 (orbitCorrection c M x) :=
  trialEnergyConfiguration_X _

private theorem trial_energy_configuration_norm (w : realFrameSpace) :
    xNorm 2 (trialEnergyConfiguration w) = ‖w‖ := by
  rw [xNorm, trialEnergyConfiguration_weight, normAmp, config_pair, Complex.ofReal_re,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The quadratic bound is uniform over all masks. -/
theorem orbit_correction_bound (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (M : OrbitMask) {x : Amp}, X 2 x →
      xNorm 2 (orbitCorrection c M x) ≤ C * xNorm 2 x ^ 2 := by
  obtain ⟨K, hK, hBound⟩ := orbit_mask_riesz_bound c
  refine ⟨4 * K, by positivity, ?_⟩
  intro M x hx
  let u := trialStrongWhiteInput (coordinates 2 x)
  have hInput : ‖u‖ ≤ 2 * xNorm 2 x := by
    rw [show u = shift (xWeight 2 x) from trialStrongWhiteInput_coordinates hx]
    exact shift_bound hx
  change xNorm 2 (trialEnergyConfiguration (orbitMaskRiesz c M u u)) ≤ _
  rw [trial_energy_configuration_norm]
  calc
    _ ≤ K * ‖u‖ * ‖u‖ := hBound M u u
    _ = K * ‖u‖ ^ 2 := by ring
    _ ≤ K * (2 * xNorm 2 x) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hInput 2) hK.le
    _ = (4 * K) * xNorm 2 x ^ 2 := by ring

/-- A straight displacement in a conjugate configuration leaves the correction unchanged. -/
theorem orbit_correction_add_configuration (c : Constants) (M : OrbitMask) {x : Amp}
    (hx : X 2 x) (t : ℝ) (w : realFrameSpace) :
    orbitCorrection c M (x + t • trialEnergyConfiguration w) = orbitCorrection c M x := by
  have hw := trialEnergyConfiguration_X w
  have hWhite : trialStrongWhiteInput (coordinates 2 (trialEnergyConfiguration w)) = 0 := by
    rw [trialStrongWhiteInput_coordinates hw, trialEnergyConfiguration_weight, shift_config]
  have hInput : trialStrongWhiteInput (coordinates 2 (x + t • trialEnergyConfiguration w)) =
      trialStrongWhiteInput (coordinates 2 x) := by
    rw [coordinates_add hx (x_smul t hw), coordinates_smul t hw, map_add, map_smul,
      hWhite, smul_zero, add_zero]
  simp only [orbitCorrection, hInput]

private theorem configuration_sub_ae (w z : realFrameSpace) :
    configuration (w - z) =ᵐ[volume] configuration w - configuration z := by
  have h := config_add (w - z) z
  rw [sub_add_cancel] at h
  filter_upwards [h] with k hk
  change configuration (w - z) k = configuration w k - configuration z k
  rw [hk, Pi.add_apply, add_sub_cancel_right]

/-- The physical order-two difference norm is the real-frame distance. -/
theorem orbit_configuration_sub_norm (w z : realFrameSpace) :
    xNorm 2 (trialEnergyConfiguration w - trialEnergyConfiguration z) = ‖w - z‖ := by
  simpa only [xNorm, xWeight_sub, trialEnergyConfiguration_weight,
    ← normAmp_ae_eq (configuration_sub_ae w z)] using trial_energy_configuration_norm (w - z)

/-- Subtracting two configurations transfers to subtraction in the real frame in the same norm. -/
theorem orbit_configuration_sub_sub_norm (w z u : realFrameSpace) :
    xNorm 2 (trialEnergyConfiguration w - trialEnergyConfiguration z -
      trialEnergyConfiguration u) = ‖w - z - u‖ := by
  have h := (configuration_sub_ae (w - z) u).trans
    ((configuration_sub_ae w z).sub (EventuallyEq.rfl (f := configuration u)))
  simpa only [xNorm, xWeight_sub, trialEnergyConfiguration_weight, ← normAmp_ae_eq h]
    using trial_energy_configuration_norm (w - z - u)

end QG.Scalar.Dynamics.Einstein
