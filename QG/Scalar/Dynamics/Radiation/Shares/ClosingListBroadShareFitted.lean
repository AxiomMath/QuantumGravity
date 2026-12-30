import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSum
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion

/-! The quadratic share sum gives the fitted endpoint of a closing history. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {B : Shear c}

/-- Both boundary primitives vanish once the linear endpoint of the closed word is zero. -/
theorem BroadShareSum.fitted {e : Canonical.Background (base c)} {W : Windows} {δ a : ℝ}
    {L b k : ℕ → ℝ} {s : History} {z : Amp} {v y : ℕ → Amp}
    (h : BroadShareSum C w B L k s 0 0 z v) (hy : BroadShareExpansion c W δ a L b y z v)
    (he : z = freeFlight (duration s) 0 + ((dated s).map (fun a => freeFlight a.2
      (amplitude c.hbar a.1))).sum) (hs : SmallSignal L b)
    (hc : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hclose : closing c s) {r₀ : Amp} (hr : Canonical.ReturnWave e s r₀) :
    FittedReturn e s b (fun n => toEnergy c (y n)) := by
  have hz := broad_free_linear_zero hclose hy.linear he
  rw [hz] at h hy
  refine fittedReturn_of_closingListCoefficient hc hclose hr hs ?_ ?_
  · exact fun n m => (newton_energy_label c m (hy.entry.input.valid n)
      (hy.entry.input.weighted n (m+1))).1
  · have hErr := hy.error
    simp only [smul_zero, zero_add] at hErr
    apply broad_small_energy_of_coefficient hErr
    apply BroadCoefficientError.congr h
    filter_upwards [hs.1.eventually_ge_atTop 1] with n hl
    let P := broadSharePrimitive C w B (k n) (L n)
    have hZero : P 0 =ᵐ[volume] 0 := broad_share_primitive_zero C w B (k n) hl
    have hIn : toEnergy c ((0 : ℕ → Amp) n - P 0) =ᵐ[volume] 0 := by
      filter_upwards [hZero] with p hp
      simp [toEnergy, weightedAmp, hp]
    have hOut : toEnergy c (v n - P 0) =ᵐ[volume] toEnergy c (v n) := by
      filter_upwards [hZero] with p hp
      simp [toEnergy, weightedAmp, hp]
    have hFlight := flight_congr (duration s) hIn
    rw [freeFlight_zero_amp] at hFlight
    exact hOut.sub ((hFlight.add EventuallyEq.rfl).trans (EventuallyEq.of_eq (zero_add _)))

end QG.Scalar.Dynamics.Radiation
