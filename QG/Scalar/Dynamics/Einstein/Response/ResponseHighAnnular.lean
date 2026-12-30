import QG.Scalar.Dynamics.Einstein.Response.ResponseHighWait
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftFlight

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open Canonical.BH.RegularFlow (coordinates)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm coordinates_smul x_smul)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub x_sub)
open QG.Scalar.Laboratory (newton_energy_label)
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes

set_option autoImplicit false

/-- On an annular input, the coefficient of the active wait is the
canonical flight source with its shear drift removed. -/
theorem BroadActiveWait.to_response_high {c : Constants} {Y : Realized c}
    {e : Canonical.Background (base c)} {W : Windows} {δ a : ℝ}
    {f : Factors Y} {S : Sectors Y.H} {L b : ℕ → ℝ} {P : (ℕ → Amp) → Prop}
    {x : ℕ → Amp} {u : Amp} {T : ℝ}
    (h : BroadActiveWait e (lateShear c) W δ a f S L b P x u T)
    (hs : SmallSignal L b) (hu : Annular u) :
    ResponseHighWait e W δ a f S L b P x u T := by
  obtain ⟨z, hzEq⟩ := annularAmplitude_exists_label c.quantum hu (score_screen hu)
  have hz : Annular (amplitude c.hbar z) := hzEq.symm ▸ hu
  obtain ⟨p, hp⟩ := returnWave_of_closing e _ (closingPulse_closing c T z hz)
  obtain ⟨y, hy, hIntervals, hMotion, hStep, hCoefficient⟩ := h z hz hzEq p hp
  have hSource : coordinates 0 (toEnergy c p) = responseFlightSource e u T := by
    simpa only [responseFlightSource, energyData, hzEq] using
      closingPulse_returnWave_actual_gradient e T z hz hp
  have huValid : Amplitude u := hzEq ▸ amplitude_valid c.quantum z
  have huWeights (m : ℕ) : Amplitude (weightAmp (labelWeight m) u) :=
    hzEq ▸ weighted_amplitude_valid m c.quantum z
  obtain ⟨_, _, hDrift⟩ := response_drift_flight_bound (lateShear c) T
  let v (n : ℕ) := ((b n)^2)⁻¹ • (y n - freeFlight T (x n))
  let drift (n : ℕ) := freeFlight T (broadFreeDrift (lateShear c) (L n) u) -
    broadFreeDrift (lateShear c) (L n) (freeFlight T u)
  let α (n : ℕ) := 1 - broadShare W δ a (L n) (b n)
  let model (n : ℕ) := α n • (p - drift n)
  have hEnergySub (v w : Amp) : toEnergy c (v - w) = toEnergy c v - toEnergy c w := by
    funext k
    exact smul_sub _ _ _
  have hEnergySmul (s : ℝ) (v : Amp) : toEnergy c (s • v) = s • toEnergy c v := by
    funext k
    exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) s (v k)
  have hError : ClosingJetError c 0 (fun n => toEnergy c (v n - model n)) := hCoefficient 0
  refine ⟨y, hy, hIntervals, hMotion.1, hStep, ?_⟩
  refine squeeze_zero_norm' ?_ hError.2
  filter_upwards [hs.1.eventually_ge_atTop 1, hError.1] with n hL hValid
  have hpX : X 0 (toEnergy c p) := hp.2.1 0
  have hDriftX : X 0 (toEnergy c (drift n)) :=
    (hDrift hL huValid huValid huWeights huWeights).1
  have hModelX : X 0 (toEnergy c (model n)) := by
    dsimp only [model]
    rw [hEnergySmul, hEnergySub]
    exact x_smul _ (x_sub hpX hDriftX)
  have hvX : X 0 (toEnergy c (v n)) := by
    dsimp only [v]
    rw [hEnergySmul]
    exact x_smul _ (newton_energy_label c 0 (hStep.valid n) (hStep.weighted n 1)).1
  have hModelCoord : coordinates 0 (toEnergy c (model n)) =
      α n • (responseFlightSource e u T - responseDriftPart c (L n) u T) := by
    dsimp only [model, responseDriftPart, drift]
    rw [hEnergySmul, hEnergySub, coordinates_smul _ (x_sub hpX hDriftX),
      coordinates_sub hpX hDriftX, hSource]
  change ‖coordinates 0 (toEnergy c (v n)) -
      α n • (responseFlightSource e u T - responseDriftPart c (L n) u T)‖ ≤ _
  rw [← hModelCoord, ← coordinates_sub hvX hModelX, ← hEnergySub]
  exact (coordinates_norm_le_xNorm hValid.2).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

end QG.Scalar.Dynamics.Radiation
