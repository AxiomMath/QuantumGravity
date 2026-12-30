import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMotion
import QG.Scalar.Fields.Newton.Readings.HighQuadraticFlow
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadPhase
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation

/-! The signed comparison of the calibrated orbit and the quadratic flow. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation Scattering.ParticleCalibration
open Canonical.RadialDelay (Windows)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private broad_joint_track from QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)
local notation "Ical" => uIcc 0 (-1 : ℝ)
local notation "κ" => (-1 / c.hbar : ℝ)

/-- The classical calibration equation and the paid graph defect give
the joint-column variation for the actual signed colour orbit. -/
theorem orbit_calibration_variation {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    (cal : Calibration c W start D first F) (i : ℕ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {y g : ℕ → ℝ → Amp} {τ : ℕ → Amp → ℝ} {B Q : ℕ → ℝ → EndJ}
    (hCurve : ∀ᶠ n in atTop, OrbitCalibrationCurve c Ical (y n))
    (hMotion : ∀ᶠ n in atTop, OrbitCalibrationMotion c (L n) (τ n) (y n) (g n))
    (hScalar : ∀ᶠ n in atTop, ContinuousOn (fun s => τ n (toAmp c (y n s))) Ical)
    (hLine : ∀ᶠ n in atTop, ∀ s ∈ Ical, ∃ C,
      NewtonJetLine completedSectors (toAmp c (y n s)) (τ n) (g n s) (B n s) C)
    (hQ : HighQuadratic c Ical L Q)
    (hDefect : OrbitCalibrationDefect cal i L y τ B Q) :
    ∃ θ : ℕ → ℝ → ℝ, (∀ᶠ n in atTop, θ n 0 = 0) ∧ ∃ V,
      BroadVariation Jc L (-1) (fun n => broadArcFlow c (L n) (y n) (θ n) (cal.colour i).run) V := by
  let f (n : ℕ) := broadLabel c (L n) (y n)
  let w (n : ℕ) (s : ℝ) := (κ * L n) • g n s
  let α (n : ℕ) (s : ℝ) := κ * (L n)^2 * τ n (toAmp c (y n s))
  let Phase (n : ℕ) (θ : ℝ → ℝ) : Prop :=
    θ 0 = 0 ∧ ∀ s ∈ Ical, HasDerivAt θ (α n s - (pairAmp (f n s) (w n s)).im) s
  have hPhase : ∀ᶠ n in atTop, ∃ θ, Phase n θ := by
    filter_upwards [hCurve, hMotion, hScalar] with n hc hm ht
    exact broad_phase (-1) (f := f n) (g := w n) (α := α n) (continuousOn_const.mul ht)
      (fun s _ => line_valid (hc.valid s) _)
      (fun s hs => line_valid (hm.valid s hs) _)
      (fun s hs => (hm.derivative s hs).continuousAt.continuousWithinAt) hm.velocity
  choose! θ hθ using fun n (hn : ∃ θ, Phase n θ) => hn
  obtain ⟨V, hV, _⟩ := hQ.flow hL
  have hW : Stone (cal.colour i).spectrum (cal.colour i).run :=
    stoneOfGroup (cal.colour i).spectrum (cal.colour i).stone
  refine ⟨θ, hPhase.mono (fun n hn => (hθ n hn).1), V, ⟨?_, hV.columns, ?_⟩⟩
  · exact hV.orbit.mono fun n hn r v => ⟨broad_arc_zero hW r v, hn.1 r v⟩
  · intro r s hr _ v hv q hq p hp
    obtain ⟨z, hz, hTrack⟩ := broad_joint_track hV hr hq hv
    obtain ⟨x, hx, hErr⟩ := hDefect q hq z hz
    let k : ℂ := -(Complex.I * (κ : ℂ))
    obtain ⟨u, hu, hNear⟩ := hErr.smul hL k p hp
    refine ⟨u, hu, ?_⟩
    filter_upwards [hPhase, hCurve, hMotion, hLine, hTrack, hx, hNear]
      with n hPhase' hc hm hLine' hTrack' hx' hNear'
    obtain ⟨_, hLineAt⟩ := hLine' (q n) (hq n)
    have hWeight (a : ℝ) : Amplitude (weightAmp (labelWeight 1) (f n a - f n (q n))) := by
      simp only [f, broadLabel, weightAmp_sub, weightAmp_real_smul]
      exact amplitude_sub (line_valid (hc.weighted a 1) _) (line_valid (hc.weighted (q n) 1) _)
    refine ⟨k • (x n - orbitCalibrationLeading (L n) (τ n (toAmp c (y n (q n))))
      (B n (q n)) (Q n (q n)) (z n)), ?_, ?_⟩
    · exact orbit_calibration_derivative (s := s n) (z := z n) hW hLineAt
        (fun a => line_valid (hc.valid a) _) (hm.derivative (q n) (hq n)) hWeight
        (hm.moment (q n) (hq n)) ((hθ n hPhase').2 (q n) (hq n)) hTrack'.1 hTrack'.2 hx'
    · rw [smul_comm (L n : ℂ) k]
      exact hNear'

end QG.Scalar.Dynamics.Einstein
