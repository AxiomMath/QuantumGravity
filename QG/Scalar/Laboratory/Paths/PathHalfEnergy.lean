import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! The homogeneous half-energy graph used to pay the path reset. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering

variable {H : Hilbert}

/-- The unshifted weight keeps the inverse-scale price when the ordinary
input energy approaches zero. -/
def PathHalfEnergy (E : Spectrum H) (U : Unitary H H) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ {v y : H.E}, Graph (E.mult (radialFockEnergySymbol 0 (1/2))) v y →
    ∃ z, Graph (E.mult (radialFockEnergySymbol 0 (1/2))) (U v) z ∧ ‖z‖ ≤ C * ‖y‖

theorem PathHalfEnergy.trans {E : Spectrum H} {U V : Unitary H H}
    (hU : PathHalfEnergy E U) (hV : PathHalfEnergy E V) : PathHalfEnergy E (U.trans V) := by
  obtain ⟨K, hK, first⟩ := hU
  obtain ⟨M, hM, last⟩ := hV
  refine ⟨M * K, mul_nonneg hM hK, ?_⟩
  intro v y hy
  obtain ⟨u, hu, hun⟩ := first hy
  obtain ⟨z, hz, hzn⟩ := last hu
  exact ⟨z, hz, hzn.trans ((mul_le_mul_of_nonneg_left hun hM).trans_eq (mul_assoc _ _ _).symm)⟩

end QG.Scalar.Laboratory
