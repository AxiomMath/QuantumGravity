import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualInverse

/-! The nonlinear ADM loads and the flat inverse commute with translations
of the physical slice. The harmonic phase and envelope position are independent. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private theorem envelopeTranslateModes_finsetSum {ι : Type*}  (x : ℝ × Space3)
    (S : Finset ι) (f : ι → ModeDensity) :
    envelopeTranslateModes x (∑ i ∈ S, f i) = ∑ i ∈ S, envelopeTranslateModes x (f i) := by
  funext l k
  simp only [envelopeTranslateModes, Finset.sum_apply, Finset.mul_sum]

private theorem envelopeTranslateModes_add  (x : ℝ × Space3) (f g : ModeDensity) :
    envelopeTranslateModes x (f + g) = envelopeTranslateModes x f + envelopeTranslateModes x g := by
  funext l k
  simp only [envelopeTranslateModes, Pi.add_apply, mul_add]

private theorem envelopeTranslateModes_const_mul  (x : ℝ × Space3) (d : ℂ) (f : ModeDensity) :
    envelopeTranslateModes x (fun l k => d * f l k) = fun l k => d * envelopeTranslateModes x f l k := by
  funext l k
  unfold envelopeTranslateModes
  ring

private theorem envelopeTranslateModes_normalizedProduct  (x : ℝ × Space3) (f g : ModeDensity) :
    envelopeTranslateModes x (normalizedModeProduct f g) =
      normalizedModeProduct (envelopeTranslateModes x f) (envelopeTranslateModes x g) := by
  unfold normalizedModeProduct
  rw [envelopeTranslateModes_const_mul, envelopeTranslateModes_modeProduct]

/-- The translated values and rates generate the translated nonlinear value load. -/
theorem envelopeTranslateModes_rateValue  (x : ℝ × Space3)
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (j : AuxiliarySlot) :
    envelopeTranslateModes x (rateValueModes c a H W j) =
      rateValueModes c a (fun i => envelopeTranslateModes x (H i))
        (fun i => envelopeTranslateModes x (W i)) j := by
  unfold rateValueModes
  rw [envelopeTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [envelopeTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  simp only [envelopeTranslateModes_add, envelopeTranslateModes_const_mul,
    envelopeTranslateModes_normalizedProduct, envelopeTranslateModes_modeTaylorSeries]

/-- The translated values and rates generate the translated nonlinear flux load. -/
theorem envelopeTranslateModes_rateFlux  (x : ℝ × Space3)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (j : AuxiliarySlot × Axis) :
    envelopeTranslateModes x (rateFluxModes a H W j) =
      rateFluxModes a (fun i => envelopeTranslateModes x (H i))
        (fun i => envelopeTranslateModes x (W i)) j := by
  unfold rateFluxModes
  rw [envelopeTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [envelopeTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [envelopeTranslateModes_normalizedProduct, envelopeTranslateModes_modeTaylorSeries]
  congr 1
  funext l ξ
  unfold envelopeTranslateModes
  ring

/-- The flat inverse commutes with simultaneous physical translation of
the value and divergence source. -/
theorem envelopeTranslateModes_residualInverse (Q : ℝ) (x : ℝ × Space3)
    (c : Constants) (G : AuxiliarySlot → ModeDensity) (F : FluxModes) (j : AuxiliarySlot) :
    envelopeTranslateModes x (residualInverseModes c Q G F j) =
      residualInverseModes c Q (fun b => envelopeTranslateModes x (G b))
        (fun i b => envelopeTranslateModes x (F i b)) j := by
  funext l k
  rcases j with ⟨(_ | _), (_ | j)⟩ <;>
    simp only [residualInverseModes, Pi.sub_apply, valueSolveModes, symbolSlot,
      vacuumAuxInverseSymbol, vacuumRotationInverse, scalarInverseSymbol, vectorInverseSymbol,
      frequencyProjection, frequencyDot, symbolTupleOf, divergenceModes, envelopeTranslateModes,
      Fin.sum_univ_three] <;> ring

end QG.Scalar.Geometry.AuxiliaryPrice
