import QG.Canonical.EnergyDifferences
import QG.Geometry.Hamiltonian.GraphAction

/-! The first-order integrand on the energy ball and the Lie derivative
formula in the weighted calculation use the same symmetric matrices.
The source is paired at fixed auxiliary variables. -/

noncomputable section
open MeasureTheory
namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

variable {c : Constants} {y : Amp} {r : Space3 → Tensor} {a : Aux}

theorem density_eq_first (h : RegularPoint c y a) (x : Space3) :
    density c y r a x =
      firstDensity c (data y) (potentials a) (multipliers a) x + source c y r a x := by
  have hh := Matrix.isHermitian_iff_isSymm.mp (h.positive x).1
  rw [density, firstDensity, metricLie_pair hh (h.symmetric x)]
  simp only [lapse, shift, bulk, flux, connectionFlux, multipliers, advection, stretch, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_comm (partialD _ _ _) (connFlux ..),
    mul_comm (partialD _ _ _) (momentumVector ..)]
  ring

theorem action_eq_first (h : RegularPoint c y a) (hf : finite c y r a) :
    action c y r a = ∫ x, firstDensity c (data y) (potentials a) (multipliers a) x +
      source c y r a x := by
  rw [← (integral_density hf).2]
  exact integral_congr_ae (.of_forall (density_eq_first h))

theorem weighted_source (h : RegularPoint c y a) (hf : finite c y r a)
    (hw : FirstAgreement c (data y) (potentials a) (multipliers a)) :
    action c y r a =
      ∫ x, (data y).hamiltonianDensity c (potentials a) (multipliers a) x + source c y r a x :=
  (action_eq_first h hf).trans (hw.with_source hf.2.2.2).2.2

end QG.Canonical.Energy
