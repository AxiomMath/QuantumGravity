import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleSpatial
import QG.Scalar.Dynamics.Einstein.MarkedWords.SpatialBand
import QG.Scalar.Dynamics.Einstein.MarkedWords.SpatialLimit

/-! `sp:II:dy:calibrated`. Test momentum on the same normalized physical column in both the
particle and the oscillator coordinates. Spatial equivariance and uniqueness of the maximal
graph identify the limiting spatial charges. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {L : ℕ → ℝ} {p r : ℕ → Amp}

theorem calibration_flux (hf : Assigned x f) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hp : FittedCentre c L p) (hr : FittedCentre c L r)
    (hCal : JointColumn (S.jointEnergy c.hbar 1) L
      (fun n => calibrationChange f S (L n) (p n) (r n) S.vac)) :
    Tendsto (fun n => flux (p n) - flux (r n)) atTop (𝓝 0) := by
  let v (n : ℕ) := fittedFrame f S (L n) 1 (p n) S.vac
  have hNorm (n : ℕ) : ‖f.particle (v n)‖ = 1 := by
    simp only [v, LinearIsometryEquiv.norm_map, S.vac_norm]
  have h0 := (JointColumn.vacuum S c.hbar hL).ordinary hF
  have h1 := hCal.ordinary hF
  rw [hF] at h0 h1
  obtain ⟨M,hM,hStart⟩ := fitted_spatial_subpower f S hF hL hp h0
  obtain ⟨N,hN,hEnd⟩ := fitted_spatial_subpower f S hF hL hr h1
  refine momentum_centres_agree (x := x) hL hNorm hM hN ?_ ?_
  · filter_upwards [hStart] with n hn j
    obtain ⟨z,hz,hCost⟩ := hn j
    refine ⟨f.particle z,particle_momentum hf j hz,?_⟩
    rw [← Complex.coe_smul (L n * flux (p n) j), ← map_smul, ← map_sub,
      LinearIsometryEquiv.norm_map, Complex.coe_smul]
    exact hCost
  · simpa only [v, fittedFrame_calibration hf] using hEnd

end QG.Scalar.Dynamics.Einstein
