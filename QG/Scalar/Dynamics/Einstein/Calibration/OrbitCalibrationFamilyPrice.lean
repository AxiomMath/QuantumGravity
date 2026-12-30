import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinBudget
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinFlow
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPaid

/-! A single rate chosen after the localization widths covers the
operator comparison and the interval losses of both colours. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ}
    {L : ℕ → ℝ} {w : ℕ → ℝ} {hw : ∀ j, 0 < w j}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

def orbitCalibrationCost (c : Constants) {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (j p : ℕ) : ℝ :=
  max |orbitCalibrationPrice (einsteinTable c w hw) j p| (orbitThinPrice c j (hw j))

theorem orbit_calibration_cost_dominates (c : Constants) (hw : ∀ j, 0 < w j)
    (old : ℕ → ℝ) (j : ℕ) :
    highStageRate old (orbitCalibrationPrice (einsteinTable c w hw)) j ≤
      highStageRate old (orbitCalibrationCost c hw) j := by
  unfold highStageRate
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add le_rfl (Finset.sum_le_sum fun p _ =>
    (le_max_left _ (orbitThinPrice c j (hw j))).trans (le_abs_self _))

namespace OrbitBank

def row (W : Windows) (first i : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (n : ℕ) : OrbitBank :=
  ⟨W,first,i,w,hw,L n,hl n⟩

theorem row_thin_budget (cal : Calibration c W start D first (einsteinTable c w hw))
    (hWindow : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationCost c hw) j ≤ |rate j|)
    (i : ℕ) (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) :
    subpower atTop L (fun n => (row W first i hw hl n).thinPrice c) 0 :=
  orbit_calibration_thin_budget cal hL hWindow hRate
    (fun j => (orbitCalibrationPrice.stage _ j).trans
      ((le_abs_self _).trans (le_max_left _ _)))
    i (fun j => orbitThinPrice c j (hw j))
    (fun j => ⟨orbit_thin_price_nonneg c j (hw j),le_max_right _ _⟩)

end OrbitBank

end QG.Scalar.Dynamics.Einstein
