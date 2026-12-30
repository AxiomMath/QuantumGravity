import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadRotatedStrict

/-! Strong convergence of the normalized response point and positivity of its free profile. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Canonical.BH.RegularFlow QG.Scalar.Laboratory
open QG.Scalar.Geometry (coordinates_norm_le_xNorm coordinates_smul x_smul)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub xNorm_zero_eq_normAmp)
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

theorem broad_response_point {b : ℕ → ℝ} {y : ℕ → Amp} {u : Amp}
    (hu : X 2 u) (hy : ∀ᶠ n in atTop, X 2 (y n))
    (h : Tendsto (fun n => xNorm 2 ((b n)⁻¹ • y n - u)) atTop (𝓝 0)) :
    Tendsto (fun n => (b n)⁻¹ • newtonPoint (y n)) atTop (𝓝 (newtonPoint u)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hy] with n hyₙ
  have hScale : newtonPoint ((b n)⁻¹ • y n) = (b n)⁻¹ • newtonPoint (y n) := by
    simp only [newtonPoint, coordinates_smul _ hyₙ, map_smul]
  have hScaled : X 2 ((b n)⁻¹ • y n) := x_smul _ hyₙ
  rw [dist_eq_norm, ← hScale, ← newton_point_sub hScaled hu, newton_point_eq (x_sub hScaled hu)]
  exact coordinates_norm_le_xNorm (x_sub hScaled hu)

theorem broad_response_positive {c : Constants} {u : Amp}
    (hu : SmoothEnergy (toEnergy c u)) (hne : ¬ u =ᵐ[volume] 0) (s : ℝ) :
    0 < weakNorm (newtonPoint (freeFlight s (toEnergy c u))) := by
  rw [newton_point_eq (freeFlight_X s (hu 2)), weakNorm_physical,
    ← xNorm_zero_eq_normAmp, newton_free_flight_xNorm, xNorm_zero_eq_normAmp]
  have hAmp := (amplitude_norm_of_order (hu 0)).1
  rw [← ampLp_norm hAmp, norm_pos_iff]
  intro hZero
  apply broad_energy_nonzero c hne
  refine (frameRep_ampLp hAmp).symm.trans ?_
  rw [hZero]
  exact realFrame_rep_zero

end QG.Scalar.Dynamics.Radiation
