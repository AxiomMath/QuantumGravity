import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPaid
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPoint

/-! At a fixed date the label is represented in energy coordinates.
The X₂ bound controls both the energy compression and the two readings.
No decay in the incident amplitude is used. -/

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
open scoped Classical ContDiff
set_option maxRecDepth 8192
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp amplitude_norm_of_order)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core

structure OrbitCalibrationCurve (c : Constants) (I : Set ℝ) (y : ℝ → Amp) : Prop where
  valid : ∀ s, Amplitude (toAmp c (y s))
  weighted : ∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (y s)))
  continuous : Continuous (fun s => ampLp (toAmp c (y s)))
  moments : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (toAmp c (y s)))) I
  cap : ∀ s, X 2 (y s) ∧ xNorm 2 (y s) ≤ 1

theorem OrbitCalibrationCurve.energy {z : ℝ → Amp} (h : OrbitCalibrationCurve c I z) (s : ℝ) :
    Amplitude (toEnergy c (toAmp c (z s))) ∧ normAmp (toEnergy c (toAmp c (z s))) ≤ 1 ∧
      xNorm 0 (z s)^2 ≤ 1 := by
  have hEq := toEnergy_toAmp c (z s)
  obtain ⟨hv,hn⟩ := amplitude_norm_of_order (h.cap s).1
  have hBound := hn.trans (h.cap s).2
  rw [xNorm_zero_eq_normAmp,normAmp_congr hEq]
  exact ⟨(amplitude_congr hEq).mpr hv,hBound,pow_le_one₀ (Real.sqrt_nonneg _) hBound⟩

structure OrbitCalibrationTrack (c : Constants) (I : Set ℝ) (L : ℕ → ℝ)
    (y : ℕ → ℝ → Amp) : Prop where
  curve : ∀ᶠ n in atTop, OrbitCalibrationCurve c I (y n)
  moving : ∀ s : ℕ → ℝ, (∀ n, s n ∈ I) →
    OrbitCalibrationPoint c L (fun n => toAmp c (y n (s n)))

/-- Choosing a maximizing date before using the moving-column hypothesis
bounds every fixed weighted order on the entire time segment. -/
theorem OrbitCalibrationTrack.size (h : OrbitCalibrationTrack c I L y)
    (hI : IsCompact I) (hi : I.Nonempty) (m : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ I, normAmp (weightAmp (labelWeight m) (toAmp c (y n s))) ≤ C := by
  let f n s := weightAmp (labelWeight m) (toAmp c (y n s))
  have hMax (n) : ∃ s ∈ I, OrbitCalibrationCurve c I (y n) →
      ∀ u ∈ I, normAmp (f n u) ≤ normAmp (f n s) := by
    by_cases hn : OrbitCalibrationCurve c I (y n)
    · obtain ⟨s,hs,hMax⟩ := hI.exists_isMaxOn hi (hn.moments m).norm
      refine ⟨s,hs,fun _ u hu => ?_⟩
      have hBound : ‖ampLp (f n u)‖ ≤ ‖ampLp (f n s)‖ := hMax hu
      exact (ampLp_norm (hn.weighted u m)).symm.trans_le
        (hBound.trans_eq (ampLp_norm (hn.weighted s m)))
    · exact ⟨hi.choose,hi.choose_spec,fun hh => (hn hh).elim⟩
  choose s hs hMax using hMax
  obtain ⟨C,_,hC⟩ := (orbit_bounded_input (h.moving s hs).entry).size m
  refine ⟨C,?_⟩
  filter_upwards [h.curve,hC] with n hn hBound u hu
  exact (hMax n hn u hu).trans (by simpa only [mul_one] using hBound)

theorem orbit_calibration_edge {l : ℝ} {a : Amp} {d : ℕ} (hl : 1 ≤ l)
    (hd : d ∈ orbitCalibrationBank W first i l) (ha : xNorm 0 a^2 ≤ 1) :
    l*xNorm 0 a^2 + l^(9/10:ℝ) ≤ c.mass*(4*1*orbitCalibrationRadius c (W.stage (2^d)) d) := by
  let j := W.stage ((2:ℝ)^d)
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hRatio : l/(2:ℝ)^d ≤ (j:ℝ)^34 := (Finset.mem_filter.mp hd).2.2.2.2
  have hUpper := ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^d)).mp
    (hRatio.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _)))
  have hEdge : l^(9/10:ℝ) ≤ l :=
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  calc
    _ ≤ l + l := add_le_add (mul_le_of_le_one_right (zero_le_one.trans hl) ha) hEdge
    _ ≤ 4*(((j:ℝ)+1)^34 * (2:ℝ)^d) := by linarith only [hl,hUpper]
    _ = _ := by
      dsimp only [orbitCalibrationRadius,j]
      field_simp

end QG.Scalar.Dynamics.Einstein
