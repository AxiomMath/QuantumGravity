import QG.Scalar.Dynamics.Einstein.Response.ResponseAdvance
import QG.Scalar.Dynamics.Einstein.Response.ResponseHistoryJet
import QG.Scalar.Dynamics.Einstein.Response.ResponsePrimitiveLimit

/-! Propagate the order-two limit one date at a time. At each
date the leading input is the free sum of all preceding impulses,
followed by the new physical addition. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open Canonical.BH.RegularFlow
open QG.Scalar.Geometry (x_add coordinates_add coordinates_norm_le_xNorm xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (freeSpace x_sub coordinates_sub)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private toEnergy_add toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {N j₀ : ℕ} {W : Canonical.RadialDelay.Windows}
    {w : SplittingWindows N c} {L : ℕ → ℝ}

theorem response_history_advance (e : Canonical.Background X)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (hc : ResponsePulseLimit e C w)
    (hL : Tendsto L atTop atTop) (d : History) (z : Label) (T : ℝ)
    (hu : Amplitude (responseLinear c d) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (responseLinear c d)))
    {v q : ℕ → Amp} (hv : ∀ n, ScalarModel.X 0 (toEnergy c (v n))) (hq : ∀ n, ScalarModel.X 0 (toEnergy c (q n)))
    (hPrev : Tendsto (fun n => coordinates 0 (toEnergy c (v n))) atTop
      (𝓝 ((1/2:ℝ) • followSecondVariation G c d 0 0)))
    (hError : Tendsto (fun n => xNorm 0 (toEnergy c (q n - (freeFlight T (v n) +
      responseIncrement C w (L n) T (responseLinear c d + amplitude c.hbar z))))) atTop (𝓝 0)) :
    Tendsto (fun n => coordinates 0 (toEnergy c (q n))) atTop
      (𝓝 ((1/2:ℝ) • followSecondVariation G c (d ++ [(z,T)]) 0 0)) := by
  let u := responseLinear c d + amplitude c.hbar z
  let p (n : ℕ) := responseIncrement C w (L n) T u
  have hvu : Amplitude u := amplitude_add hu.1 (amplitude_valid c.quantum z)
  have hwu (m : ℕ) : Amplitude (weightAmp (labelWeight m) u) := by
    unfold u
    rw [weighted_amp_add]
    exact amplitude_add (hu.2 m) (weighted_amplitude_valid m c.quantum z)
  obtain ⟨_,_,hBound⟩ := response_primitive_bound C hw (lateShear c) T
  have hp : ∀ᶠ n in atTop, ScalarModel.X 0 (toEnergy c (p n)) :=
    (hL.eventually_ge_atTop 1).mono fun _ hl => (hBound hl hvu hvu hwu hwu).1
  have hInc := (response_primitive_limit e hG hGeq hGid C hw hc T hvu hwu).comp hL
  have hFlight := ((phaseFreeFlight T).continuous.tendsto _).comp hPrev
  have hModel : Tendsto (fun n => coordinates 0 (toEnergy c (freeFlight T (v n) + p n))) atTop
      (𝓝 ((1/2:ℝ) • followSecondVariation G c (d ++ [(z,T)]) 0 0)) := by
    rw [response_second_append, smul_add, ← map_smul]
    refine (hFlight.add hInc).congr' ?_
    filter_upwards [hp] with n hn
    rw [toEnergy_add,toEnergy_flight,coordinates_add (freeFlight_X T (hv n)) hn]
    exact congrArg (· + coordinates 0 (toEnergy c (p n))) (phaseFreeFlight_coordinates T (hv n))
  let r (n : ℕ) := q n - (freeFlight T (v n) + p n)
  have hCorr : Tendsto (fun n => coordinates 0 (toEnergy c (q n)) -
      coordinates 0 (toEnergy c (freeFlight T (v n) + p n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hError
    filter_upwards [hp] with n hn
    have hm : ScalarModel.X 0 (toEnergy c (freeFlight T (v n) + p n)) := by
      rw [toEnergy_add,toEnergy_flight]
      exact x_add (freeFlight_X T (hv n)) hn
    have hr : toEnergy c (r n) = toEnergy c (q n) - toEnergy c (freeFlight T (v n) + p n) := by
      funext k
      exact smul_sub _ _ _
    rw [← coordinates_sub (hq n) hm]
    exact (coordinates_norm_le_xNorm (x_sub (hq n) hm)).trans_eq (congrArg (xNorm 0) hr.symm)
  simpa only [sub_add_cancel, zero_add] using hCorr.add hModel

end QG.Scalar.Fields
