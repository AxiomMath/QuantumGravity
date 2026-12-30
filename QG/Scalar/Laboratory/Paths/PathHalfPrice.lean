import QG.Scalar.Laboratory.Paths.PathHalfEnergy
import QG.Scalar.Laboratory.Paths.PathRegisteredPrice
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Spectral.Forms

/-! The homogeneous half-energy graph pays the upper path price. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering Spectral

set_option autoImplicit false

/-- Transport the true launch law into the ordinary coordinates and square the
unshifted half-energy bound in the common mass units. -/
theorem pathUpperCore_of_halfEnergy {c : Constants} {x : Realized c}
    (h : PathHalfEnergy x.F.energy (x.J.trans x.energyMap)) : PathUpperCore x := by
  obtain ⟨C, _, hBound⟩ := h
  have hFree : x.F.energy.nonnegative := (freeOrbit x.F c.quantum).positive
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hSymbol : radialFockEnergySymbol 0 (1/2) = rad := by
    funext e
    rw [radialFockEnergySymbol, zero_add, ← Real.sqrt_eq_rpow, rad]
  have hMoment {v y : x.H.E} (hy : Graph x.F.energy.root v y) :
      (∫⁻ e, ENNReal.ofReal (e / c.mass) ∂x.F.energy.law v) =
        ENNReal.ofReal (‖y‖ ^ 2 / c.mass) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (((rootDom hFree v).mp hy.choose).div_const _)
      ((positiveAE hFree v).mono fun _ he => div_nonneg he hMass.le),
      integral_div, ← rootMoment hFree hy]
  refine ⟨C ^ 2 + 1, by positivity, ?_⟩
  intro v hv
  have hvRoot := operatorToRoot hFree hv
  let y := x.F.energy.root ⟨v, hvRoot⟩
  have hy : Graph x.F.energy.root v y := ⟨hvRoot, rfl⟩
  have hy' : Graph (x.F.energy.mult (radialFockEnergySymbol 0 (1/2))) v y := by
    rw [hSymbol]
    exact hy
  obtain ⟨z, hz, hzNorm⟩ := hBound hy'
  rw [hSymbol] at hz
  change Graph x.F.energy.root ((x.J.trans x.energyMap) v) z at hz
  have hLaw := transportLaw (Fields.sharpReturn_energy_transport x) (x.J v)
  change x.F.energy.law ((x.J.trans x.energyMap) v) = x.D.energy.law (x.J v) at hLaw
  simp only [kineticMean, id_eq]
  rw [← hLaw, hMoment hz, hMoment hy, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hMass.le
  calc
    ‖z‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzNorm 2
    _ = C ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
    _ ≤ (C ^ 2 + 1) * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end QG.Scalar.Laboratory
