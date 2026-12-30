import QG.Scalar.Fields.Returns.Closing.RareReturnInstalledFactors

/-! The regular-factor commutator on the reached ideal orbit. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- Decompose the exact local Duhamel coefficient using the installed
factor order. The regular-factor term uses the laboratory free energy
before and after the selected regular unitary, on the input obtained
after the preceding factors. The following radial unitary carries it
before inverse dilation. No low-occupation substitution is used here. -/
theorem rareReturn_closing_factor_clock_coefficient {f : Factors x}
    (hAssigned : Assigned x f) (L p : ℝ) {u y y₁ y₂ y₃ : x.H.E} {K₁ K₂ K₃ : ℝ} :
    let P (a : x.H.E) := f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission a))))
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    Graph x.F.energy.operator (P u) y₁ →
    Graph x.F.energy.operator (f.regular (P u)) y₂ →
    Graph x.F.energy.operator (f.radial (f.regular (P u))) y₃ →
    x.F.energy.graphBound p (D (f.radial (f.regular (y₁ - P y)))) K₁ →
    x.F.energy.graphBound p (D (f.radial (y₂ - f.regular y₁))) K₂ →
    x.F.energy.graphBound p (D (y₃ - f.radial y₂)) K₃ →
    Graph x.F.energy.operator (U u) y₃ ∧
      x.F.energy.graphBound p (D (y₃ - U y)) (K₁ + K₂ + K₃) := by
  intro P U D h₁ h₂ h₃ hK₁ hK₂ hK₃
  have hProduct (v : x.H.E) : U v = f.radial (f.regular (P v)) :=
    rareReturn_assigned_energy_order hAssigned v
  refine ⟨hProduct u ▸ h₃, ?_⟩
  obtain ⟨z₁, hz₁, hn₁⟩ := hK₁
  obtain ⟨z₂, hz₂, hn₂⟩ := hK₂
  obtain ⟨z₃, hz₃, hn₃⟩ := hK₃
  refine ⟨z₁ + z₂ + z₃, ?_, ?_⟩
  · have h := graphMem.mpr ((x.F.energy.power p).graph.add_mem
      ((x.F.energy.power p).graph.add_mem (graphMem.mp hz₁) (graphMem.mp hz₂))
      (graphMem.mp hz₃))
    change Graph (x.F.energy.power p)
      (D (f.radial (f.regular (y₁ - P y))) + D (f.radial (y₂ - f.regular y₁)) +
        D (y₃ - f.radial y₂)) (z₁ + z₂ + z₃) at h
    convert h using 1
    simp only [hProduct, map_sub]
    abel
  · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hn₁ hn₂)) hn₃)

end QG.Scalar.Fields
