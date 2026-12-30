import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTerms

/-! Control of the reading coefficients on any moving member of
the retained dyadic bank. The fixed moment order comes before
the eventual lower bound on the stage. -/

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
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core
variable {K : ℕ → OrbitCalibrationTerms c}

theorem orbit_calibration_read_selected (hI : IsCompact I)
    (hL : Tendsto L atTop atTop)
    (paid : OrbitCalibrationPaid F W L d)
    (hData : ∀ᶠ n in atTop, OrbitCalibrationData W start D first F I (L n) (d n) (y n) (K n))
    (hBound : ∀ m, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ I,
      normAmp (weightAmp (labelWeight m) (toAmp c (y n s))) ≤ C) :
    let j (n : ℕ) := W.stage ((2:ℝ)^(d n))
    let T n := orbitCalibrationRead c (d n) (j n)
    let t n f := orbitCalibrationSymbol (j n) (orbitCalibrationReading c (j n) (d n) (L n) f)
    let B n := (K n).readFirst (j n) (d n) (L n) (y n)
    let Q n := (K n).readSecond (j n) (d n) (L n) (y n)
    let P k n := (K n).readPoly (j n) (d n) (L n) (y n) k
    HighExpansion c I L y T t B Q ∧
      ∀ k ≥ 3, (∀ᶠ n in atTop, BroadRegular Jc I k (P k n)) ∧
        HighOrder c I L 3 (fun n s =>
          let e : ℂ := ((L n)⁻¹ : ℝ)
          P k n s - ((t n (toAmp c (y n s)):ℂ) • 1 + e • B n s + e^2 • Q n s)) ∧
        OrbitReadApprox c I L y T k (P k) := by
  intro j T t B Q P
  let C n p := max 1 ((K n).cost p)
  have hC (n p) : 1 ≤ C n p := le_max_left _ _
  have hPay (p) : subpower atTop (Real.log ∘ L) (fun n => C n p) 0 := by
    obtain ⟨M,hM⟩ := hBound (2*p+324)
    have hj : Tendsto (fun n => (j n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp paid.top
    refine high_subpower_mono (paid.read p) ?_
    filter_upwards [hData,hM,hj.eventually_ge_atTop M] with n hn hM' hj'
    obtain ⟨_,_,_,_,hc,_,_,price⟩ := hn
    rw [abs_of_nonneg (zero_le_one.trans (hC n p))]
    exact (max_eq_right (hc p)).trans_le (price p (fun s hs => (hM' s hs).trans hj'))
  have hOp : subpower atTop L (fun n => ‖T n‖) 0 := by
    refine high_subpower_mono paid.gate (.of_forall fun n => ?_)
    rw [abs_of_nonneg (norm_nonneg _)]
    exact orbit_calibration_read_norm c (d n) (j n)
  refine orbit_calibration_read_expansion (r := fun n => (2:ℝ)^(d n))
    (K := fun n => (j n:ℝ)^34) (B := fun n => (j n:ℝ)^128)
    (g := fun n => orbitCalibrationSymbol (j n))
    (w := fun n => orbitCalibrationLeg c (d n) (j n))
    (A := fun n => (K n).addend) (U := fun n => (K n).line)
    hI hL hOp ?_ hC hPay ?_
  · filter_upwards [hData] with n hn
    obtain ⟨_,_,_,_,_,curve,_⟩ := hn
    exact ⟨orbit_calibration_smooth (j n),fun _ _ => orbit_calibration_bound (j n) _,
      fun v m => orbit_calibration_read_wave c (d n) (j n) m v,curve⟩
  · filter_upwards [hData] with n hn
    obtain ⟨_,_,_,_,hc,_,cost,_⟩ := hn
    intro s hs p
    dsimp only [C]
    rw [max_eq_right (hc p)]
    exact cost s hs p

end QG.Scalar.Dynamics.Einstein
