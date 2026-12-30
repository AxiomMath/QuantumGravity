import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedFlightPhase
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedMate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The signed-time integral of the bracket and its shear endpoint terms. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

/-- The oriented time integral of a fixed bracket mode along free flight. -/
def pulseBracketFlight (c : Constants) (T : ℝ) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) : ℂ :=
  ∫ s in (0 : ℝ)..T, pulseBracketMode c (freeFlight s f) k b

theorem pulseBracketFlight_mate (c : Constants) (T : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    pulseBracketFlight c T f (-k) (fun i => !(b i)) = conj (pulseBracketFlight c T f k b) := by
  simp only [pulseBracketFlight, pulseBracketMode_mate, intervalIntegral, integral_conj, map_sub]

theorem pulseBracketFlight_constant (c : Constants) (T : ℝ) (f : Amp) (k : Shell 3)
    (hk : 0 < momentumRadius k) (b : Bool) :
    pulseBracketFlight c T f k (fun _ => b) = 0 := by
  simp only [pulseBracketFlight, pulseBracketMode_constant c _ k hk b, intervalIntegral.integral_zero]

private theorem pulseFlightPhase_continuous (q A : ℂ) :
    Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * q) * A) :=
  (Complex.continuous_ofReal.mul continuous_const).cexp.mul continuous_const

/-- Each bracket mode is integrable on every oriented time interval. -/
theorem pulseBracketMode_intervalIntegrable (c : Constants) (T : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    IntervalIntegrable (fun s => pulseBracketMode c (freeFlight s f) k b) volume 0 T := by
  simp only [pulseBracketMode_freeFlight]
  exact (pulseFlightPhase_continuous _ _).intervalIntegrable 0 T

private theorem pulseEnergyMode_intervalIntegrable (c : Constants) (T : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    IntervalIntegrable (fun s => pulseEnergyMode c (freeFlight s f) k b) volume 0 T := by
  simp only [pulseEnergyMode_freeFlight]
  exact (pulseFlightPhase_continuous _ _).intervalIntegrable 0 T

private theorem pulseShearMode_hasDerivAt (c : Constants) (s : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    HasDerivAt (fun t => pulseShearMode c (freeFlight t f) k b)
      ((Complex.I * pulseModeRate k b) * pulseShearMode c (freeFlight s f) k b) s := by
  let q : ℂ := Complex.I * pulseModeRate k b
  have hp :
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * q)) (Complex.exp ((s : ℂ) * q) * q) s := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const q).cexp
  simp only [pulseShearMode_freeFlight]
  exact (hp.mul_const (pulseShearMode c f k b)).congr_deriv (by dsimp only [q]; ring)

private theorem pulseBracketFlight_energy_mode (c : Constants) (T : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    (∫ s in (0 : ℝ)..T, pulseEnergyMode c (freeFlight s f) k b) =
      pulseShearMode c f k b - pulseShearMode c (freeFlight T f) k b +
        pulseBracketFlight c T f k b := by
  let q : ℂ := Complex.I * pulseModeRate k b
  have hD : IntervalIntegrable (fun s => q * pulseShearMode c (freeFlight s f) k b) volume 0 T := by
    simp only [pulseShearMode_freeFlight]
    exact (continuous_const.mul (pulseFlightPhase_continuous _ _)).intervalIntegrable 0 T
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => pulseShearMode_hasDerivAt c s f k b) hD
  have hStart : pulseShearMode c (freeFlight 0 f) k b = pulseShearMode c f k b := by
    simp [pulseShearMode_freeFlight]
  have hAdd :
      pulseBracketFlight c T f k b =
        (∫ s in (0 : ℝ)..T, pulseEnergyMode c (freeFlight s f) k b) +
          ∫ s in (0 : ℝ)..T, q * pulseShearMode c (freeFlight s f) k b :=
    intervalIntegral.integral_add (pulseEnergyMode_intervalIntegrable c T f k b) hD
  rw [hAdd, hFTC, hStart]
  ring

/-- Integrating the energy sum gives the shear endpoint difference and
the integrated bracket sum, for either sign of the flight time. -/
theorem pulseBracketFlight_energy (c : Constants) (T : ℝ) (f : Amp) (k : Shell 3) :
    (∫ s in (0 : ℝ)..T, ∑ b, pulseEnergyMode c (freeFlight s f) k b) =
      (∑ b, pulseShearMode c f k b) - (∑ b, pulseShearMode c (freeFlight T f) k b) +
        ∑ b, pulseBracketFlight c T f k b := by
  rw [intervalIntegral.integral_finsetSum (fun b _ => pulseEnergyMode_intervalIntegrable c T f k b)]
  simp_rw [pulseBracketFlight_energy_mode, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end QG.Scalar.Dynamics.Radiation
