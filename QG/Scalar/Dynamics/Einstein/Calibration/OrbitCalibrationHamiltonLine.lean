import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationHamiltonLabel
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSystem

/-! The directional derivative of the installed Hamiltonian on a label line. -/

noncomputable section

open MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The installed Hamiltonian has the normalized label variation on
every line whose direction has all label weights. -/
theorem OrbitBank.variation (S : OrbitBank) (c : Constants) {x : Amp} (hx : Amplitude x)
    (ha : Amplitude (toAmp c x)) :
    ∀ h : Amp, Amplitude h → (∀ k, Amplitude (weightAmp (labelWeight k) h)) →
      HasDerivAt (fun r : ℝ => orbitCalibrationHamiltonian S.windows S.first S.colour
        (einsteinTable c S.widths S.width_pos) S.L (toAmp c x + r • h))
        (-2 * (pairAmp (orbitHamiltonLabel c (fderiv ℝ (S.energy c) (orbitPoint hx))) h).im) 0 := by
  intro h hh hWeights
  have hE : Amplitude (toEnergy c h) :=
    (Geometry.Dirichlet.amplitude_norm_of_order (QG.Scalar.Laboratory.newton_energy_label c 0 hh (hWeights 1)).1).1
  let y := orbitPoint hx
  let v := orbitPoint hE
  have hLine : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have hDiff := ((S.smooth c).differentiable (by simp) y).hasFDerivAt
  have hDeriv := hDiff.comp_hasDerivAt_of_eq 0 hLine (by simp)
  change HasDerivAt (fun r : ℝ => S.energy c (y + r • v)) (fderiv ℝ (S.energy c) y v) 0 at hDeriv
  rw [← orbit_hamilton_label_pair c (fderiv ℝ (S.energy c) y) hE] at hDeriv
  apply hDeriv.congr_of_eventuallyEq
  refine .of_forall fun r => ?_
  have hAdd : toEnergy c (toAmp c x + r • h) = toEnergy c (toAmp c x) + r • toEnergy c h := by
    funext p
    simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm (Real.sqrt (c.hbar * ‖p‖)) r]
  have he : toEnergy c (toAmp c x + r • h) =ᵐ[volume] x + r • toEnergy c h := by
    rw [hAdd]
    exact (toEnergy_toAmp c x).add Filter.EventuallyEq.rfl
  have hSum := amplitude_add hx (line_valid hE r)
  have hEnergy := amplitude_of_ae_eq hSum he.symm
  dsimp only
  rw [S.installed (amplitude_add ha (line_valid hh r)) hEnergy]
  apply congrArg (S.energy c)
  dsimp only [y, v]
  rw [← orbit_point_smul r hE (line_valid hE r), ← orbit_point_add hx (line_valid hE r)]
  exact Subtype.ext (ampLp_congr hEnergy hSum he)

end QG.Scalar.Dynamics.Einstein
