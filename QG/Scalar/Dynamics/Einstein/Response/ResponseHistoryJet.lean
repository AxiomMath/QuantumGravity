import QG.Scalar.Dynamics.Einstein.Response.FreeDerivStep
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! Linear and quadratic recursions for a history with signed waits. -/

noncomputable section

open Filter
open scoped Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private followFree followFree_append followFree_energy followFree_eq_dated
  followFree_smooth flight_zero_vector followSecondVariation_append
  from QG.Scalar.Fields.Returns.Laws.ClosingConcatenation
open private toEnergy_add toEnergy_zero from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false

/-- The linear response amplitude obtained by freely transporting each kick. -/
def responseLinear (c : Constants) (d : History) : Amp :=
  followFree (amplitude c.hbar) d 0

private theorem response_linear_energy (c : Constants) (d : History) :
    followFree (energyData c) d 0 = toEnergy c (responseLinear c d) := by
  simpa only [responseLinear, toEnergy_zero] using followFree_energy c d (0 : Amp)

/-- The final letter adds its impulse before its signed wait. -/
theorem response_linear_append (c : Constants) (d : History) (z : Label) (T : ℝ) :
    responseLinear c (d ++ [(z, T)]) =
      freeFlight T (responseLinear c d + amplitude c.hbar z) := by
  simp only [responseLinear, followFree_append, followFree]

/-- In order-zero energy coordinates the linear response is the first
derivative of the scaled canonical history. -/
theorem response_linear_first {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (d : History) :
    coordinates 0 (toEnergy c (responseLinear c d)) =
      deriv (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0 := by
  let v := followFree (energyData c) d 0
  have hv : X 2 v := followFree_smooth c d (x_zero 2)
  have hLower {y : Amp} (hy : X 2 y) :
      coordinates 0 y = (scaleBase.comp scaleBase) (coordinates 2 y) :=
    (coordinates_lower (m := 0) (lower_X (by decide : 1 ≤ 2) hy).1).trans
      (congrArg scaleBase (coordinates_lower (m := 1) hy))
  have hDated : v = ((dated d).map (fun a => freeFlight a.2 (energyData c a.1))).sum := by
    simp only [v, followFree_eq_dated, flight_zero_vector, zero_add]
  have hFirst := scaled_history_first_variation e d
  rw [← hDated] at hFirst
  have hDeriv := (scaleBase.comp scaleBase).hasFDerivAt.comp_hasDerivAt 0 hFirst
  rw [← hLower hv] at hDeriv
  obtain ⟨ε, hε, _, hSmooth, _⟩ := scaled_history_smooth e d
  rw [← response_linear_energy]
  refine (hDeriv.congr_of_eventuallyEq ?_).deriv.symm
  filter_upwards [eventually_mem_set.mpr (Metric.ball_mem_nhds (0 : ℝ) hε)] with t ht
  exact hLower (hSmooth.1 t ht 2)

/-- The appended wait transports the previous second variation and adds
the oriented quadratic source on the kicked linear response. -/
theorem response_second_append (G : Phase → Phase) (c : Constants) (d : History)
    (z : Label) (T : ℝ) :
    followSecondVariation G c (d ++ [(z, T)]) 0 0 =
      phaseFreeFlight T (followSecondVariation G c d 0 0) +
        ∫ s in 0..T, flightSpeed (T-s) (vacuumGradientSecond G
          (coordinates 2 (freeFlight s (toEnergy c (responseLinear c d + amplitude c.hbar z))))) := by
  simp only [followSecondVariation_append, response_linear_energy, followSecondVariation,
    toEnergy_add, energyData]

end QG.Scalar.Fields
