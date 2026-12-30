import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandSlices
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCommutator
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowEnergy
import QG.Boson.Cone

/-! The unit slice's energy multiplier is the pulled-back laboratory
cutoff, including the unchanged spectators. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical.RadialDelay QG.Spectral
open QG.Scalar.Scattering QG.Scalar.Scattering.ParticleCalibration
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private calibrationGated_energy from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCommutator

private theorem calibrationEnergy_scaledTotal {n : ℕ} (c : Constants) (r : ℝ) (k : Shell n) :
    (freeTotal (c.hbar/r) k).1 = (freeTotal c.hbar k).1 / r := by
  simp only [freeTotal_time, div_eq_mul_inv]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The laboratory energy marker pulled into a dyadic slice acts by
the actual energy with `ℏ/r` on the Cartesian list of the common Fock
carrier. The statement includes every bounded cutoff and every vector. -/
theorem responseCalibration_pulledRowEnergy (x : Realized c) (d : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (v : x.H.E) :
    x.F.energy.bounded (fun e => responseCalibrationRowEnergySymbol D (e/(2 : ℝ)^d)) v =
      responseCalibrationRowEnergy (fockCoordinates x.F) c ((2 : ℝ)^d) D v := by
  let r := (2 : ℝ)^d
  let f := responseCalibrationRowEnergySymbol D
  have hf := responseCalibration_rowEnergySymbol_borel hD
  have hfr : IsBoundedBorel (fun e => f (e/r)) := by
    obtain ⟨C,hC⟩ := hf.2
    exact ⟨hf.1.comp (measurable_id.div_const r), C, fun e => hC _⟩
  apply wave_extensionality x.F
  intro n
  filter_upwards [fock_energy_bounded_wave x.F hfr n v,
    fock_energy_bounded_wave ((fockCoordinates x.F).fock (c.hbar/r)) hf n v]
    with k h₁ h₂
  change x.F.wave n (x.F.energy.bounded (fun e => f (e/r)) v) k =
    x.F.wave n (responseCalibrationRowEnergy (fockCoordinates x.F) c r D v) k
  change x.F.wave n (responseCalibrationRowEnergy (fockCoordinates x.F) c r D v) k = _ at h₂
  rw [h₁, h₂, calibrationEnergy_scaledTotal]
  rfl

theorem responseCalibration_gatedRowEnergy (x : Realized c) (W : Windows)
    (start cap : ℝ) (d : ℕ) {D : ℝ} (hD : 0 ≤ D) (v : x.H.E) :
    gated x W start cap d (x.F.energy.bounded (responseCalibrationRowEnergySymbol D) v) =
      responseCalibrationRowEnergy (fockCoordinates x.F) c ((2 : ℝ)^d) D
        (gated x W start cap d v) := by
  rw [calibrationGated_energy x W start cap d (responseCalibration_rowEnergySymbol_borel hD),
    responseCalibration_pulledRowEnergy x d hD]

end QG.Scalar.Fields
