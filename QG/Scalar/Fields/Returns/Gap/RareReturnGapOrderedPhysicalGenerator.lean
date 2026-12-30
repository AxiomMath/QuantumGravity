import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalAverage
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMerge

/-! The literal bounded signed shell rows assemble with their adjoints
on the low occupations. The chronological colour prefix is kept as a
finite sum of the two-stage averaged rows. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private SplitPlane incidentMeasure splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private physicalOpeningShell_operator from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMerge
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

def rareReturn_ordered_physicalAveragedOpening (S : Sectors H) (A : Finset ℕ)
    (T : ℕ → Axis → Axis → (Lp ℂ 2 (incidentMeasure spectator) →L[ℂ]
      Lp ℂ 2 (splitMeasure spectator))) : Op H :=
  ∑ n ∈ A, (Real.sqrt 2 : ℂ) • ∑ i : Axis, ∑ j : Axis,
    (rareReturn_ordered_physicalPairCoord S i j).adjoint.comp
      ((T n i j).comp (rareReturn_ordered_physicalSingleCoord S))

/-- The concrete averaged upward opening prefix is the physical
bounded prefix times the signed Stone phase. Both spectral averages
are identified before taking the adjoint or summing a colour. -/
theorem rareReturn_ordered_physicalAveragedOpening_eq (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (A : Finset ℕ)
    (P : ∀ n, RareReturnOrderedShellAverages c D n)
    (T : ℕ → Axis → Axis → (Lp ℂ 2 (incidentMeasure spectator) →L[ℂ]
      Lp ℂ 2 (splitMeasure spectator)))
    (hT : ∀ n ∈ A, ∀ i j f, T n i j f =ᵐ[splitMeasure spectator] fun z =>
      rareReturn_ordered_shellAverage (P n) z.1
        (-Complex.I*rareReturn_gapMixedCoefficient c cut D n i j z.1) * f (z.1.1+z.1.2,z.2)) :
    rareReturn_ordered_physicalAveragedOpening S A T =
      (-Complex.I) • rareReturn_ordered_physicalOpening S c cut D A := by
  rw [rareReturn_ordered_physicalAveragedOpening, rareReturn_ordered_physicalOpening, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h n₀ j := (rareReturn_ordered_physicalMixed_average spectator c cut D n n₀ j (P n)
    (T n n₀ j) (hT n hn n₀ j)).1
  simp_rw [h, physicalOpeningShell_operator, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ← Finset.smul_sum]
  rw [smul_comm]

/-- The assembled bounded generator is the sum of the signed upward
rows and their adjoints in the original carrier. -/
def rareReturn_ordered_physicalSignedLow (S : Sectors H) (signedOneTwo signedTwoThree : Op H) : Op H :=
  rareReturn_orderedRaise S 1 signedOneTwo + rareReturn_orderedRaise S 2 signedTwoThree +
    ((rareReturn_orderedRaise S 1 signedOneTwo).adjoint +
      (rareReturn_orderedRaise S 2 signedTwoThree).adjoint)

private theorem physicalRaise_smul (S : Sectors H) (n : ℕ) (z : ℂ) (B : Op H) :
    rareReturn_orderedRaise S n (z • B) = z • rareReturn_orderedRaise S n B := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [orderedRaise_apply, smul_apply, map_smul]

theorem rareReturn_ordered_physicalSignedLow_eq (S : Sectors H) (U V : Op H) :
    rareReturn_ordered_physicalSignedLow S ((-Complex.I) • U) ((-Complex.I) • V) =
      rareReturn_orderedLowAction S U V := by
  unfold rareReturn_ordered_physicalSignedLow rareReturn_orderedLowAction
  rw [physicalRaise_smul S 1, physicalRaise_smul S 2]
  simp only [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_add]

/-- The two opening phases cancel in the scalar part of the second
column. In particular, either colour order gives the positive scalar
contraction after identifying its literal averages. -/
theorem rareReturn_ordered_physicalSignedReturn_eq (S : Sectors H) (U V : Op H) (u : H.E) :
    (rareReturn_orderedRaise S 1 ((-Complex.I) • V)).adjoint
        (rareReturn_orderedRaise S 1 ((-Complex.I) • U) u) =
      (rareReturn_orderedRaise S 1 V).adjoint (rareReturn_orderedRaise S 1 U u) := by
  rw [physicalRaise_smul S 1 (-Complex.I) V, physicalRaise_smul S 1 (-Complex.I) U]
  simp only [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_apply, smul_smul]
  change (-Complex.I * Complex.I) • _ = _
  rw [neg_mul, Complex.I_mul_I, neg_neg, one_smul]

end QG.Scalar.Fields
