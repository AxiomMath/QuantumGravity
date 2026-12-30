import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationReadSelected
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRawSelected
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSandwich

/-! `sp:II:dy:cal-transport`. Translate the seven slots between the two readings, then
restore both sharp gates on the actual physical column. -/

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

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core
variable {K : ℕ → OrbitCalibrationTerms c}

theorem orbit_calibration_selected (cal : Calibration c W start D first F)
    (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2) (hI : IsCompact I)
    (hL : Tendsto L atTop atTop)
    (paid : OrbitCalibrationPaid F W L d)
    (hData : ∀ᶠ n in atTop, OrbitCalibrationData W start D first F I (L n) (d n) (y n) (K n))
    (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n))
    (hc : ∀ᶠ n in atTop, OrbitCalibrationCurve c I (y n))
    (hBound : ∀ m, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ I,
      normAmp (weightAmp (labelWeight m) (toAmp c (y n s))) ≤ C) :
    let j (n : ℕ) := W.stage ((2:ℝ)^(d n))
    let a (n : ℕ) := ((2:ℝ)^(d n)/L n)^2
    OrbitCalibrationJet c I L y (fun n => dyad (base c) W start D first F (d n))
      (fun n => a n • orbitCalibrationScalar F (j n) (d n) (L n))
      (fun n s => (a n:ℂ) • (K n).first F (j n) (d n) (L n) (y n) s)
      (fun n s => (a n:ℂ) • (K n).second F (j n) (d n) (L n) (y n) s)
      (fun n k s => (a n:ℂ) • (K n).polynomial (j n) (d n) (L n) (y n) k s) 10 := by
  intro j a
  let G (n : ℕ) : Op completedHilbert := gate (base c) W start D (d n)
  let P k n := (K n).readPoly (j n) (d n) (L n) (y n) k
  let R n := (K n).rawPoly (L n)
  obtain ⟨hRead,hTaylor⟩ := orbit_calibration_read_selected hI hL paid hData hBound
  obtain ⟨hRaw,hReg,hTail,hZero⟩ := orbit_calibration_raw_selected hL paid hData hd hc
  have hProduct := orbit_calibration_product hRead hRaw hL hI
  refine orbit_calibration_scale (r := fun n => (2:ℝ)^(d n))
    (U := fun n => G n * (K n).Z * G n)
    (P := fun n => (K n).polynomial (j n) (d n) (L n) (y n))
    hL hI paid.factor ?_ hProduct ?_ ?_
  · filter_upwards [hd,hData] with n hn hK
    obtain ⟨hf,_,hRange⟩ := (orbitCalibrationBank.mem cal).mp hn
    have hb := (hRange.bounds (cal.late (d n) hf)).1
    exact ⟨(pow_le_pow_left₀ (by positivity) hb 2).trans_eq (pow_mul (L n) 2 2).symm,hK.2.2.1⟩
  · intro k hk
    obtain ⟨hPc,hP,_⟩ := hTaylor k hk
    exact (orbit_calibration_product_polynomial (P := P k) (R := R) hRead hRaw hL
      hPc hReg hP hTail).2
  · intro s hs hx v hv p hp k hk
    have hk' : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith only [hp,hk])
    obtain ⟨_,hP,hApp⟩ := hTaylor k hk'
    have hP₀ : HighOrder c I L 0 (P k) := (hRead.centered hL hP).2
    exact orbit_calibration_sandwich hL cal i hD hLarge (.of_forall hs) hd hx hApp v hv hP₀ hZero
      (fun n => (K n).Z) (orbit_calibration_action hL paid hData s) hp hk

end QG.Scalar.Dynamics.Einstein
