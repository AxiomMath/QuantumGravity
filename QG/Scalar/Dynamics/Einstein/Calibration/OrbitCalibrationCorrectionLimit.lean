import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCorrection
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskLimit
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

/-! Strong convergence of the two bank corrections in the physical energy norm. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newtonStrongCentre)

set_option autoImplicit false

/-- The sum of the two masked corrections approaches the correction of the uncut centre. -/
theorem orbit_correction_bank_limit (c : Constants) (W : Windows) (first : ℕ)
    {v : Amp} (_hv : X 2 v) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => xNorm 2 (newtonStrongCentre c v -
      orbitCorrection c (OrbitMask.bank W first 0 (hl n)) v -
      orbitCorrection c (OrbitMask.bank W first 1 (hl n)) v - v)) atTop (𝓝 0) := by
  let u := trialStrongWhiteInput (coordinates 2 v)
  let w := trialEinsteinStrongRiesz c u u
  let a (n : ℕ) := orbitMaskRiesz c (OrbitMask.bank W first 0 (hl n)) u u
  let b (n : ℕ) := orbitMaskRiesz c (OrbitMask.bank W first 1 (hl n)) u u
  have hBank : Tendsto (fun n => a n + b n) atTop (𝓝 w) :=
    orbit_mask_riesz_bank_limit c W first u u hl hL
  have hConst : Tendsto (fun _ : ℕ => w) atTop (𝓝 w) := tendsto_const_nhds
  have hError : Tendsto (fun n => ‖w - a n - b n‖) atTop (𝓝 0) := by
    simpa only [sub_add_eq_sub_sub, sub_self, norm_zero] using (hConst.sub hBank).norm
  apply hError.congr
  intro n
  change ‖w - a n - b n‖ = xNorm 2
    (v + trialEnergyConfiguration w - trialEnergyConfiguration (a n) -
      trialEnergyConfiguration (b n) - v)
  rw [show v + trialEnergyConfiguration w - trialEnergyConfiguration (a n) -
      trialEnergyConfiguration (b n) - v =
        trialEnergyConfiguration w - trialEnergyConfiguration (a n) -
          trialEnergyConfiguration (b n) by abel, orbit_configuration_sub_sub_norm]

end QG.Scalar.Dynamics.Einstein
