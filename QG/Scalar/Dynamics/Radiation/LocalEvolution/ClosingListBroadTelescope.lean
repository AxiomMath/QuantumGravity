import QG.Scalar.Fields.Newton.Cubic.NewtonCubicShell
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

/-! The coefficient and the freely propagated linear endpoint of a broad history. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields
open private toEnergy_add toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave

set_option autoImplicit false

/-- The head pulse contributes its coefficient transported through the suffix. -/
theorem broad_coefficient_cons {c : Constants} {N : ℕ} {w : SplittingWindows N c}
    {A : Shear c} {C : WickVertexCubeFamily N} {l : ℝ} {z : Label} {T : ℝ} {d : History}
    {u v h g h' v' : Amp}
    (hc : toEnergy c (freeFlight T g - h') =ᵐ[volume]
      pulseCoefficient w completedSectors (newtonCubicContact C w) A T
        (u + amplitude c.hbar z) l)
    (ht : v' =ᵐ[volume] freeFlight (duration d) (toEnergy c (freeFlight T (v + g - h) - h')) +
      closingListCoefficient c w completedSectors (newtonCubicContact C w) A l
        (freeFlight T (u + amplitude c.hbar z)) d) :
    v' =ᵐ[volume] freeFlight (duration ((z, T) :: d)) (toEnergy c (v - h)) +
      closingListCoefficient c w completedSectors (newtonCubicContact C w) A l u ((z, T) :: d) := by
  have hSplit : toEnergy c (freeFlight T (v + g - h) - h') =
      freeFlight T (toEnergy c (v - h)) + toEnergy c (freeFlight T g - h') := by
    rw [show v + g - h = (v - h) + g by abel, freeFlight_add_amp,
      add_sub_assoc, toEnergy_add, toEnergy_flight]
  rw [hSplit, freeFlight_add_amp, ← freeFlight_add_time] at ht
  have hTransport := flight_congr (duration d) hc
  simpa only [ScalarModel.duration, List.map_cons, List.sum_cons, closingListCoefficient, add_assoc] using
    ht.trans ((EventuallyEq.rfl.add hTransport).add EventuallyEq.rfl)

/-- An annular linear endpoint of a closing history vanishes pointwise. -/
theorem broad_free_linear_zero {c : Constants} {d : History} (hd : closing c d)
    {u : Amp} (hu : Annular u)
    (he : u = freeFlight (duration d) 0 +
      ((dated d).map (fun a => freeFlight a.2 (amplitude c.hbar a.1))).sum) : u = 0 := by
  apply Measure.eq_of_ae_eq (μ := volume) _
    (continuous_pi fun i => (hu.2.1 i 0).continuous) continuous_zero
  simpa only [he, freeFlight_zero_amp, zero_add] using hd.2

end QG.Scalar.Dynamics.Radiation
