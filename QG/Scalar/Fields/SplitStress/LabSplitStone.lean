import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountScale

/-! The field graph on a positive power scale splits into its ordinary and
quadratic Wick generators. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral

set_option autoImplicit false

/-- On the first inverse-power range the maximal physical field is the
ordinary displacement generator minus the Wick quadratic divided by ℏ. -/
theorem labSplitStone_graphInverse {c : Constants} {H : Hilbert} {E : Spectrum H}
    (a : Shear c) (S : Sectors H) (b : WhiteBasis) (hE : PowerScale S c.hbar E)
    (z : Label) (w : H.E) :
    let f := amplitude c.hbar z
    let v := graphInverse E 1 w
    ∃ u y : H.E, Graph (generators a S b f).2.operator v u ∧
      Graph ((a.form (shift f)).quadraticPart.stoneSpectrum S b).operator v y ∧
      Graph (a.field S b z).operator v (u - (1 / c.hbar) • y) := by
  intro f v
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hOrdinary := (generators_spec a S b hf).2
  obtain ⟨_, _, hLinear⟩ := ordinary_linear_graph_on_scale S c.quantum hE 0
  obtain ⟨U, _, _, _, _, _, hU, _, _⟩ :=
    hLinear hf (weighted_amplitude_valid 1 c.quantum z) hOrdinary
  obtain ⟨_, _, hQuadratic⟩ := a.wick_quadratic_graph_estimates S b hE 0
  obtain ⟨Q, _, _, _, _, _, hQ, _, _⟩ :=
    hQuadratic f hf (weighted_amplitude_valid 0 c.quantum z)
  obtain ⟨_, _, _, hField⟩ := a.graph_estimates b hE 0
  obtain ⟨T, _, _, _, _, _, hT, _, _⟩ := hField z
  have hSplit : T = U - ((1 / c.hbar : ℝ) : ℂ) • Q := by
    apply coherent_ext c.quantum hE.nonnegative (hE.core zero_le_one)
    intro p q x hx
    obtain ⟨u, hu, hOrdCoeff⟩ := ordinary_graph S hf (config_valid q) hOrdinary
    obtain ⟨y, hy, hWickCoeff⟩ := (a.form (shift f)).quadraticPart.coherent_graph S b q
    obtain ⟨t, ht, hFieldCoeff⟩ := a.field_graph S b z q
    have hTx := hT x
    have hUx := hU x
    have hQx := hQ x
    rw [hx] at hTx hUx hQx
    rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      graphUnique hTx ht, graphUnique hUx hu, graphUnique hQx hy,
      hFieldCoeff p, hOrdCoeff (config_valid p), hWickCoeff p]
    simp only [f, Shear.symbol, WickForm.quadraticPart, zero_apply, Complex.ofReal_zero, mul_zero,
      sub_zero, zero_sub, Shear.form_B, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_div, Complex.ofReal_one]
    ring
  refine ⟨U w, Q w, hU w, hQ w, ?_⟩
  simpa only [hSplit, sub_apply, smul_apply, Complex.coe_smul] using hT w

/-- The same splitting on a vector with a prescribed first power graph value. -/
theorem labSplitStone_graph {c : Constants} {H : Hilbert} {E : Spectrum H}
    (a : Shear c) (S : Sectors H) (b : WhiteBasis) (hE : PowerScale S c.hbar E)
    (z : Label) {v w : H.E} (hv : Graph (E.power 1) v w) :
    let f := amplitude c.hbar z
    ∃ u y : H.E, Graph (generators a S b f).2.operator v u ∧
      Graph ((a.form (shift f)).quadraticPart.stoneSpectrum S b).operator v y ∧
      Graph (a.field S b z).operator v (u - (1 / c.hbar) • y) := by
  have hv' := (graphInverse_iff hE.nonnegative 1 v w).mp (by simpa only [Nat.cast_one] using hv)
  rw [hv']
  exact labSplitStone_graphInverse a S b hE z w

end QG.Scalar.Fields
