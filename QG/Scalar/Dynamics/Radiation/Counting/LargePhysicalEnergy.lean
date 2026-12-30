import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts

/-! The normalized energy coordinate in the actual joint resolution. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral
open private chargeCoordinateGraph from QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts

/-- A generator graph at the installed exit is the energy-coordinate graph
of the normalized joint charge after subtracting the same fitted scalar. -/
theorem fitted_energy_coordinate_graph {c : Constants} {x : Realized c}
    (b : ℝ) (C : Four) {v z : x.H.E} (hz : Graph x.D.energy.operator v z) :
    let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
    Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) 0).operator
      v (((b ^ 2)⁻¹ : ℝ) • (z - C.1 • v)) := by
  intro T
  have hT : Measurable T := by dsimp [T]; fun_prop
  let e (p : Four) : ℂ := p.1
  have he : Measurable e := Complex.continuous_ofReal.measurable.comp measurable_fst
  have hz' : Graph (x.C.charge.mult e) v z := by rwa [← jointEnergy x.C]
  have hShift := graphAdd he measurable_const hz' (graphConst x.C.charge v (-((C.1 : ℝ) : ℂ)))
  have hMeas : Measurable (e + fun _ => (-((C.1 : ℝ) : ℂ))) := he.add measurable_const
  have hNorm := graphSmul hMeas hShift (((b ^ 2)⁻¹ : ℝ) : ℂ)
  have hSymbol : (((b ^ 2)⁻¹ : ℝ) : ℂ) • (e + fun _ => (-((C.1 : ℝ) : ℂ))) =
      fun p => (at4 (T p) 0 : ℂ) := by
    funext p
    change (((b ^ 2)⁻¹ : ℝ) : ℂ) * ((p.1 : ℂ) + -(C.1 : ℂ)) =
      (((b ^ 2)⁻¹ * (p.1 - C.1) : ℝ) : ℂ)
    rw [← sub_eq_add_neg, Complex.ofReal_mul, Complex.ofReal_sub]
  rw [hSymbol] at hNorm
  exact (chargeCoordinateGraph x.C.charge hT 0 _ _).mpr
    (by simpa only [neg_smul, Complex.coe_smul, sub_eq_add_neg] using hNorm)

end QG.Scalar.Dynamics.Radiation
