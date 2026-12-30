import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFamilyPrice
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFamilyIntervals
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationObservation

/-! The signed colour on the registered bank. Its representative at
zero is the incident energy amplitude, even at the second entrance. -/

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
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ}
    {L : ℕ → ℝ} {w : ℕ → ℝ} {hw : ∀ j, 0 < w j}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}
variable {r : ℝ} {x p : ℕ → Amp} {y : ℕ → ℝ → Amp} {hl : ∀ n, 0 < L n}

local notation "Ical" => uIcc 0 (-1:ℝ)

theorem Family.arc (h : Family (row W first i hw hl) c r x y)
    (hp : OrbitCalibrationPoint c L p) (he : ∀ n, toEnergy c (p n) =ᵐ[volume] x n)
    (hL : Tendsto L atTop atTop)
    (hPay : subpower atTop L (fun n => (row W first i hw hl n).thinPrice c) 0) :
    OrbitCalibrationArc W first i (einsteinTable c w hw) L x (fun n => y n (-1)) := by
  let g n := if hn : (row W first i hw hl n).Flow c r (x n) (y n) then hn.gradient else 0
  refine ⟨fun n => Flow.path (y n),g,h.track hp he hL hPay,?_,?_⟩
  · filter_upwards [h.flow] with n hn
    rw [show g n = hn.gradient by simp only [g,dite_eq_left hn]]
    exact hn.motion
  · filter_upwards [h.flow] with n hn
    exact ⟨(Flow.path_eq _ left_mem_uIcc).trans hn.initial,Flow.path_eq _ right_mem_uIcc⟩

theorem two_small (c : Constants) : ∃ r, Small c r ∧ Small c (r/2) := by
  have hi : Tendsto (fun r : ℝ => r/2) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using ht.div_const 2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact half_pos (show 0 < r from hr)
  exact ((eventually_small c).and (hi.eventually (eventually_small c))).exists

/-- Both signed paths and the weighted tests needed to compare their
quantum evolutions. The first endpoint is the second initial value. -/
theorem two_families (cal : Calibration c W start D first (einsteinTable c w hw))
    (hWindow : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationCost c hw) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hp : OrbitCalibrationPoint c L p)
    (hr : Small c r) (hr' : Small c (r/2))
    (hx : ∀ᶠ n in atTop, xNorm 2 (toEnergy c (p n)) ≤ r/4) :
    ∃ y z : ℕ → ℝ → Amp, Family (row W first 0 hw hl) c (r/2) (fun n => toEnergy c (p n)) y ∧
      Family (row W first 1 hw hl) c r (fun n => y n (-1)) z ∧
      OrbitCalibrationArc W first 0 (einsteinTable c w hw) L
        (fun n => toEnergy c (p n)) (fun n => y n (-1)) ∧
      OrbitCalibrationArc W first 1 (einsteinTable c w hw) L
        (fun n => y n (-1)) (fun n => z n (-1)) := by
  have hPay := fun i => row_thin_budget cal hWindow hRate i hL hl
  have he (n : ℕ) : toEnergy c (p n) =ᵐ[volume] toEnergy c (p n) := .refl _ _
  obtain ⟨y,hy⟩ := solve_family (row W first 0 hw hl) hr' hp he
    (by rw [show r/2/2 = r/4 by ring]; exact hx)
  have hp' := hy.moving hp he hL (hPay 0) (s := fun _ => -1) (fun _ => right_mem_uIcc)
  have he' (n : ℕ) := toEnergy_toAmp c (y n (-1))
  obtain ⟨z,hz⟩ := solve_family (row W first 1 hw hl) hr hp' he'
    (hy.flow.mono fun _ hn => hn.cap (-1))
  exact ⟨y,z,hy,hz,hy.arc hp he hL (hPay 0),hz.arc hp' he' hL (hPay 1)⟩

end OrbitBank

end QG.Scalar.Dynamics.Einstein
