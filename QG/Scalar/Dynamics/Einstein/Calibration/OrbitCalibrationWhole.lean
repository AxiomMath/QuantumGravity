import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSelected
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSum

/-! The finite jet of an installed colour, at all required orders. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L : ℕ → ℝ} {y g : ℕ → ℝ → Amp} {p r z : ℕ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Ical" => uIcc 0 (-1:ℝ)

theorem orbit_calibration_whole (cal : Calibration c W start D first F) (i : ℕ)
    (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hw : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationPrice F) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop) (track : OrbitCalibrationTrack c Ical L y) :
    ∃ B Q P, OrbitCalibrationJet c Ical L y
      (fun n => orbitCalibrationSum c W start D first F i (L n))
      (fun n => orbitCalibrationHamiltonian W first i F (L n)) B Q P 11 := by
  let D' (n : ℕ) := orbitCalibrationBank W first i (L n)
  let j (d : ℕ) := W.stage ((2:ℝ)^d)
  let a (n d : ℕ) := ((2:ℝ)^d/L n)^2
  obtain ⟨K,hK⟩ := track.select cal isCompact_uIcc hL i
  let T (_ d : ℕ) := dyad (base c) W start D first F d
  let τ (n d : ℕ) := a n d • orbitCalibrationScalar F (j d) d (L n)
  let B (n d : ℕ) (s : ℝ) := (a n d:ℂ) • (K n d).first F (j d) d (L n) (y n) s
  let Q (n d : ℕ) (s : ℝ) := (a n d:ℂ) • (K n d).second F (j d) d (L n) (y n) s
  let P (n d k : ℕ) (s : ℝ) := (a n d:ℂ) • (K n d).polynomial (j d) d (L n) (y n) k s
  refine ⟨_,_,_,OrbitCalibrationJet.sum (T := T) (τ := τ) (B := B) (Q := Q) (P := P)
    (loss := 10) hL D' (orbit_calibration_bank_price cal hw hRate hL i) ?_⟩
  intro φ hφ d hd
  have hData : ∀ᶠ n in atTop, OrbitCalibrationData W start D first F Ical (L (φ n)) (d n)
      (y (φ n)) (K (φ n) (d n)) := by
    filter_upwards [hφ.eventually hK,hd] with n hAll hn
    exact hAll _ hn
  refine orbit_calibration_selected cal hD hLarge isCompact_uIcc (hL.comp hφ)
    (orbit_calibration_paid cal hw hRate (hL.comp hφ) hd) hData hd (hφ.eventually track.curve) ?_
  intro m
  obtain ⟨C,hC⟩ := track.size isCompact_uIcc ⟨0,left_mem_uIcc⟩ m
  exact ⟨C,hφ.eventually hC⟩

end QG.Scalar.Dynamics.Einstein
