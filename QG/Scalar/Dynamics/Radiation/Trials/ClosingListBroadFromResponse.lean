import QG.Scalar.Dynamics.Einstein.Response.ResponseHighWait
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadCoefficientDrift
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadDriftWeight

/-! Recover the active wait coefficient from the ordinary response on a fixed exit. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open Canonical.BH.RegularFlow (coordinates)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false

/-- The order-zero response on the supplied motion determines the full active
wait coefficient for the same exit and every return representative. -/
theorem broad_active_from_response {c : Constants} {Y : Realized c}
    {e : Canonical.Background (base c)} {W : Canonical.RadialDelay.Windows} {δ a : ℝ}
    {f : Factors Y} {S : Sectors Y.H} {L b : ℕ → ℝ} {x y : ℕ → Amp} {u : Amp} {T : ℝ}
    (hy : BroadEntry c L b y)
    (hMotion : BroadMotion Y S L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => pulseRadialWait f (L n * T)))
    (hStep : MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2)
      (fun n => y n - freeFlight T (x n)))
    (hB : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      let v := ((b n)^2)⁻¹ • (y n - freeFlight T (x n))
      Amplitude (toAmp c v) ∧ normAmp (toAmp c v) ≤ C)
    (hW : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      xNorm m (toEnergy c (((b n)^2)⁻¹ • (y n - freeFlight T (x n)))) ≤ C)
    (h : Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (y n - freeFlight T (x n)))) -
      (1 - broadShare W δ a (L n) (b n)) •
        (responseFlightSource e u T - responseDriftPart c (L n) u T)) atTop (𝓝 0)) :
    BroadActiveWait e (lateShear c) W δ a f S L b (fun _ => True) x u T := by
  intro z hz hzEq p hp
  refine ⟨y, trivial, hy.intervals, hMotion, hStep, ?_⟩
  let v (n : ℕ) := ((b n)^2)⁻¹ • (y n - freeFlight T (x n))
  let α (n : ℕ) := 1 - broadShare W δ a (L n) (b n)
  let d (n : ℕ) := freeFlight T (broadFreeDrift (lateShear c) (L n) u) -
    broadFreeDrift (lateShear c) (L n) (freeFlight T u)
  have hSource : coordinates 0 (toEnergy c p) = responseFlightSource e u T := by
    simpa only [responseFlightSource, energyData, hzEq] using
      closingPulse_returnWave_actual_gradient e T z hz hp
  have hα : ∀ᶠ n in atTop, |α n| ≤ 1 := Eventually.of_forall fun n => by
    have hShare := broad_share_unit W δ a (L n) (b n)
    dsimp only [α]
    rw [abs_of_nonneg (sub_nonneg.mpr hShare.2)]
    exact sub_le_self _ hShare.1
  have hDrift : MiddleInput (fun _ => 1) d :=
    broad_drift_weight (lateShear c) L T (hzEq ▸ hz)
  have hv := broad_input_smul hStep (fun n => ((b n)^2)⁻¹)
  have hValid : ∀ᶠ n in atTop, Amplitude (v n) ∧ SmoothEnergy (toEnergy c (v n)) :=
    Eventually.of_forall fun n =>
      ⟨hv.valid n, fun m => (newton_energy_label c m (hv.valid n) (hv.weighted n (m + 1))).1⟩
  have hCoord : Tendsto (fun n => coordinates 0 (toEnergy c (v n)) -
      α n • (coordinates 0 (toEnergy c p) - coordinates 0 (toEnergy c (d n)))) atTop (𝓝 0) := by
    simpa only [v, α, d, responseDriftPart, hSource] using h
  exact broad_coefficient_drift hp.1 hp.2.1 hα hDrift hValid hB hW hCoord

end QG.Scalar.Dynamics.Radiation
