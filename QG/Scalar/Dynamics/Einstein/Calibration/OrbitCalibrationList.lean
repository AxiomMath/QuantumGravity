import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRow
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBank

/-! The common degree-seven expansion for every signed term in
the installed table at a selected scale. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private BandKernel.pairedPrice from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxRecDepth 8192

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {j j' d : ℕ} {start D : ℝ}

local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

def orbitCalibrationValues (ps : List (BandKernel c j)) (l r : ℝ) : Amp → ℝ :=
  (ps.map fun P => orbitCalibrationValue P l r).sum

theorem orbit_calibration_list (ps : List (BandKernel c j)) :
    ∃ B : ℕ → ℝ, (∀ p, 1 ≤ B p) ∧ ∀ {W : Windows} {d : ℕ},
      W.stage (2^d) = j → Late c W d → ∀ start D : ℝ,
      ∀ {l : ℝ}, 1 ≤ l → l/(2:ℝ)^d ≤ ((j:ℝ)+1)^34 → (l/(2:ℝ)^d)⁻¹ ≤ ((j:ℝ)+1)^34 →
      ∀ {f : ℝ → Amp}, (∀ s, Amplitude (f s)) →
        (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) →
        Continuous (fun s => ampLp (f s)) → (∀ s, Amplitude (toEnergy c (f s))) →
        (∀ s, normAmp (toEnergy c (f s))^2 ≤ 1) →
      let G := gate (base c) W start D d
      let X := (ps.map fun P => ((2:ℝ)^d)^2 • (G * P.lab (base c) d * G)).sum
      OrbitCalibrationRow c j d l f G X (orbitCalibrationValues ps l (2^d)) B := by
  induction ps with
  | nil =>
    refine ⟨fun _ => 7,fun _ => by norm_num,?_⟩
    intros
    exact OrbitCalibrationRow.nil
  | cons P ps ih =>
    obtain ⟨B,hB,hP⟩ := orbit_calibration_row P
    obtain ⟨C,hC,hps⟩ := ih
    refine ⟨B+C,fun p => (hB p).trans (le_add_of_nonneg_right (zero_le_one.trans (hC p))),?_⟩
    intro W d hj hd start D l hl h₁ h₂ f hf hw hc he hCap
    exact (hP hj hd start D hl h₁ h₂ hf hw hc he hCap).add
      (hps hj hd start D hl h₁ h₂ hf hw hc he hCap)

def orbitCalibrationRawPrice (F : Table c) (j : ℕ) : ℕ → ℝ :=
  (orbit_calibration_list (F j)).choose

theorem orbitCalibrationRawPrice.one (F : Table c) (j p : ℕ) :
    1 ≤ orbitCalibrationRawPrice F j p :=
  (orbit_calibration_list (F j)).choose_spec.1 p

theorem orbit_calibration_dyad {first i : ℕ} {F : Table c} {l : ℝ}
    (cal : Calibration c W start D first F) (hl : 1 ≤ l)
    (hd : d ∈ orbitCalibrationBank W first i l)
    {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hw : ∀ s m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hc : Continuous (fun s => ampLp (f s))) (he : ∀ s, Amplitude (toEnergy c (f s)))
    (hCap : ∀ s, normAmp (toEnergy c (f s))^2 ≤ 1) :
    let j := W.stage (2^d)
    OrbitCalibrationRow c j d l f (gate (base c) W start D d)
      (dyad (base c) W start D first F d) (orbitCalibrationValues (F j) l (2^d))
      (orbitCalibrationRawPrice F j) := by
  intro j
  obtain ⟨hFirst,_,hLo,hHi⟩ := (orbitCalibrationBank.mem cal).mp hd
  have hLate := cal.late d hFirst
  have hJ : (j:ℝ)^34 ≤ ((j:ℝ)+1)^34 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _
  have hLo' : (l/(2:ℝ)^d)⁻¹ ≤ (j:ℝ)^34 := by
    have hj : 0 < (j:ℝ) := by
      exact_mod_cast (show 0 < j from lt_of_lt_of_le (by decide : 0 < 3) hLate.stage)
    exact (inv_le_comm₀ (by have := zero_lt_one.trans_le hl; positivity) (pow_pos hj 34)).mpr hLo
  rw [dyad,ite_eq_left hFirst]
  exact (orbit_calibration_list (F j)).choose_spec.2 rfl hLate start D hl (hHi.trans hJ)
    (hLo'.trans hJ) hf hw hc he hCap

end QG.Scalar.Dynamics.Einstein
