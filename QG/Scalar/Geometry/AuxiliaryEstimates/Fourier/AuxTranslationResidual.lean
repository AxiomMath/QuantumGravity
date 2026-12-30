import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualInverse

/-! The nonlinear ADM loads and the flat inverse commute with translations
of the physical slice. The harmonic phase changes along with space. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private theorem physicalTranslateModes_finsetSum {ι : Type*} (Q : ℝ) (x : Space3)
    (S : Finset ι) (f : ι → ModeDensity) :
    physicalTranslateModes Q x (∑ i ∈ S, f i) = ∑ i ∈ S, physicalTranslateModes Q x (f i) := by
  funext l k
  simp only [physicalTranslateModes, Finset.sum_apply, Finset.mul_sum]

private theorem physicalTranslateModes_add (Q : ℝ) (x : Space3) (f g : ModeDensity) :
    physicalTranslateModes Q x (f + g) = physicalTranslateModes Q x f + physicalTranslateModes Q x g := by
  funext l k
  simp only [physicalTranslateModes, Pi.add_apply, mul_add]

private theorem physicalTranslateModes_const_mul (Q : ℝ) (x : Space3) (d : ℂ) (f : ModeDensity) :
    physicalTranslateModes Q x (fun l k => d * f l k) = fun l k => d * physicalTranslateModes Q x f l k := by
  funext l k
  unfold physicalTranslateModes
  ring

private theorem physicalTranslateModes_normalizedProduct (Q : ℝ) (x : Space3) (f g : ModeDensity) :
    physicalTranslateModes Q x (normalizedModeProduct f g) =
      normalizedModeProduct (physicalTranslateModes Q x f) (physicalTranslateModes Q x g) := by
  unfold normalizedModeProduct
  rw [physicalTranslateModes_const_mul, physicalTranslateModes_modeProduct]

/-- The translated values and rates generate the translated nonlinear value load. -/
theorem physicalTranslateModes_rateValue (Q : ℝ) (x : Space3)
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (j : AuxiliarySlot) :
    physicalTranslateModes Q x (rateValueModes c a H W j) =
      rateValueModes c a (fun i => physicalTranslateModes Q x (H i))
        (fun i => physicalTranslateModes Q x (W i)) j := by
  unfold rateValueModes
  rw [physicalTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [physicalTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  simp only [physicalTranslateModes_add, physicalTranslateModes_const_mul,
    physicalTranslateModes_normalizedProduct, physicalTranslateModes_modeTaylorSeries]

/-- The translated values and rates generate the translated nonlinear flux load. -/
theorem physicalTranslateModes_rateFlux (Q : ℝ) (x : Space3)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (j : AuxiliarySlot × Axis) :
    physicalTranslateModes Q x (rateFluxModes a H W j) =
      rateFluxModes a (fun i => physicalTranslateModes Q x (H i))
        (fun i => physicalTranslateModes Q x (W i)) j := by
  unfold rateFluxModes
  rw [physicalTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [physicalTranslateModes_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [physicalTranslateModes_normalizedProduct, physicalTranslateModes_modeTaylorSeries]
  congr 1
  funext l ξ
  unfold physicalTranslateModes
  ring

/-- The flat inverse commutes with simultaneous physical translation of
the value and divergence source. -/
theorem physicalTranslateModes_residualInverse (Q : ℝ) (x : Space3)
    (c : Constants) (G : AuxiliarySlot → ModeDensity) (F : FluxModes) (j : AuxiliarySlot) :
    physicalTranslateModes Q x (residualInverseModes c Q G F j) =
      residualInverseModes c Q (fun b => physicalTranslateModes Q x (G b))
        (fun i b => physicalTranslateModes Q x (F i b)) j := by
  funext l k
  rcases j with ⟨(_ | _), (_ | j)⟩ <;>
    simp only [residualInverseModes, Pi.sub_apply, valueSolveModes, symbolSlot,
      vacuumAuxInverseSymbol, vacuumRotationInverse, scalarInverseSymbol, vectorInverseSymbol,
      frequencyProjection, frequencyDot, symbolTupleOf, divergenceModes, physicalTranslateModes,
      Fin.sum_univ_three] <;> ring

end QG.Scalar.Geometry.AuxiliaryPrice
