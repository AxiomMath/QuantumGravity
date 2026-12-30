import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledEnergy

/-! Pull the laboratory spectral projection through the original scattering gate. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Canonical.RadialDelay QG.Spectral
open QG.Scalar.Scattering QG.Scalar.Scattering.ParticleCalibration
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private calibrationGated_energy from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCommutator
open private calibrationEnergy_scaledTotal from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledEnergy

/-- The laboratory spectral projection becomes the same row cut on the
full pulled-back Cartesian endpoints, including every spectator. -/
theorem responseCalibration_gatedRowCut {c : Constants} (x : Realized c) (W : Windows)
    (start cap D : ℝ) (d : ℕ) (v : x.H.E) :
    gated x W start cap d (x.F.energy.P (Icc 0 D) v) =
      responseCalibrationRowCut (fockCoordinates x.F) c ((2 : ℝ)^d) D
        (gated x W start cap d v) := by
  let r := (2 : ℝ)^d
  let f := ind (Icc 0 D : Set ℝ)
  have hD : MeasurableSet (Icc (0 : ℝ) D) := measurableSet_Icc
  have hf : IsBoundedBorel f := indBB hD
  have hfr : IsBoundedBorel (fun e => f (e/r)) := by
    obtain ⟨C,hC⟩ := hf.2
    exact ⟨hf.1.comp (measurable_id.div_const r), C, fun e => hC _⟩
  rw [← boundedInd x.F.energy hD, calibrationGated_energy x W start cap d hf]
  unfold responseCalibrationRowCut
  rw [← boundedInd ((fockCoordinates x.F).fock (c.hbar/r)).energy hD]
  apply wave_extensionality x.F
  intro n
  let u := gated x W start cap d v
  filter_upwards [fock_energy_bounded_wave x.F hfr n u,
    fock_energy_bounded_wave ((fockCoordinates x.F).fock (c.hbar/r)) hf n u] with k h₁ h₂
  change x.F.wave n (x.F.energy.bounded (fun e => f (e/r)) u) k =
    x.F.wave n (((fockCoordinates x.F).fock (c.hbar/r)).energy.bounded f u) k
  change x.F.wave n (((fockCoordinates x.F).fock (c.hbar/r)).energy.bounded f u) k = _ at h₂
  rw [h₁, h₂, calibrationEnergy_scaledTotal]
  rfl

end QG.Scalar.Fields
