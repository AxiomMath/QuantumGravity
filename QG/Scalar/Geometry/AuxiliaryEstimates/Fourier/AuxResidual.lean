import QG.Scalar.Geometry.Dirichlet.RateContraction

/-! The source and flux coefficients of the actual first auxiliary variation.
These pointwise identities are independent of the choice of derivations
used to construct the rates. -/

noncomputable section
namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

def valueSource (c : Constants) (H : DensityValues) (D E : DensityRates)
    (l : AuxiliarySlot) : ℝ :=
  ∑ i, ∑ j, rateEntryVariation c H l i j * D.entry i * E.entry j

def fluxSource (c : Constants) (H : DensityValues) (D : DensityRates)
    (l : AuxiliarySlot × Axis) : ℝ :=
  ∑ i, ∑ j, (rateEntry c H i j - rateEntry c flatValues i j) *
    (rateGradientEntry l i * D.entry j + D.entry i * rateGradientEntry l j)

theorem fluxSource_flat (c : Constants) (D : DensityRates) (l : AuxiliarySlot × Axis) :
    fluxSource c flatValues D l = 0 := by
  simp [fluxSource]

/-- The exact value source plus gradient-test flux after removing the flat rate form.
Integration by parts puts the flux in divergence form. -/
theorem residual_sources (c : Constants) (H : DensityValues) (D : DensityRates)
    (u : AuxiliaryJetSpace) (hH : 0 < H.metric.det) :
    fderiv ℝ (densityAtJet c H D) 0 u - flatRateForm c D (ratesOfJet u) =
      (∑ l : AuxiliarySlot, valueSource c H D D l * u (.inl l)) +
        ∑ l : AuxiliarySlot × Axis, fluxSource c H D l * u (.inr l) := by
  rw [densityJet_first_expand c H D u hH, flatRateForm_expand, add_sub_assoc]
  simp only [valueSource, fluxSource, Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- The increment of the value source includes the old-rate cross terms
and the change of the coefficient on the old rates. -/
theorem valueSource_sub (c : Constants) (H H' : DensityValues) (D E : DensityRates)
    (l : AuxiliarySlot) :
    valueSource c H' (D.shiftBy E 1) (D.shiftBy E 1) l - valueSource c H D D l =
      valueSource c H' D E l + valueSource c H' E D l + valueSource c H' E E l +
        (valueSource c H' D D l - valueSource c H D D l) := by
  simp only [valueSource, DensityRates.entry_shiftBy, one_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The increment of the flux uses the new coefficient on the change of
rates and the difference of coefficients on the old rates. -/
theorem fluxSource_sub (c : Constants) (H H' : DensityValues) (D E : DensityRates)
    (l : AuxiliarySlot × Axis) :
    fluxSource c H' (D.shiftBy E 1) l - fluxSource c H D l =
      fluxSource c H' E l + (fluxSource c H' D l - fluxSource c H D l) := by
  simp only [fluxSource, DensityRates.entry_shiftBy, one_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end QG.Scalar.Geometry.AuxiliaryPrice
