import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalThreePrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalAverage

/-! Finite colour prefixes for the ordered tensor-to-two-scalar branch. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private incidentMeasure splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private scalarDescendantWave spectator unitIncident_fst_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private scalarTripleSpin pairSpinLp splitToTriple
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private physicalTensorScalarCoord physicalTensorScalarFamily
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private tensorScalarVertex_measurable tensorScalarVertexConstant tensorScalarVertexConstant_nonneg
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock

variable {H : Hilbert}

def rareReturn_ordered_physicalTensorScalarPrefix (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (B : Finset ℕ) : Op H :=
  ∑ b ∈ B, rareReturn_ordered_physicalTensorScalarShell S c cut D b

private theorem physicalTensorScalarShell_smul_family (S : Sectors H) {n : ℕ}
    (F : Spins n → H.E →L[ℂ] SpinWave n) (z : ℂ) :
    rareReturn_ordered_physicalLift S (fun s => z • F s) =
      z • rareReturn_ordered_physicalLift S F := by
  simp only [rareReturn_ordered_physicalLift, ContinuousLinearMap.comp_smul, Finset.smul_sum]

/-- The signed three-scalar raising operator retains the two literal
averages of the tensor-to-scalar kernel on each spin component. -/
theorem rareReturn_ordered_physicalTensorScalarAveraged_eq (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (B : Finset ℕ)
    (P : ∀ n, RareReturnOrderedShellAverages c D n)
    (T : ℕ → Axis → Axis → (Lp ℂ 2 (incidentMeasure (volume : Measure Space3)) →L[ℂ]
      Lp ℂ 2 (splitMeasure (volume : Measure Space3))))
    (hT : ∀ n ∈ B, ∀ i j f, T n i j f =ᵐ[splitMeasure (volume : Measure Space3)] fun z =>
      rareReturn_ordered_shellAverage (P n) z.1
        (-Complex.I * rareReturn_gapVertexCoefficient cut D n
          (rareReturn_tensorScalarVertex c i j) z.1) * f (z.1.1+z.1.2,z.2)) :
    (∑ n ∈ B, rareReturn_ordered_physicalLift S (fun s : Spins 3 =>
      if s = scalarTripleSpin then
        (2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis,
          splitToTriple.toContinuousLinearMap.comp ((T n i j).comp (pairSpinLp S i j))
      else 0)) =
      (-Complex.I) • rareReturn_ordered_physicalTensorScalarPrefix S c cut D B := by
  rw [rareReturn_ordered_physicalTensorScalarPrefix, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h (i j : Axis) : T n i j = (-Complex.I) • rareReturn_tensorScalarBlock volume c cut D n i j :=
    (rareReturn_ordered_physicalVertex_average (volume : Measure Space3) c cut D n (P n)
      (rareReturn_tensorScalarVertex c i j) (tensorScalarVertex_measurable c i j)
      (tensorScalarVertexConstant c) (tensorScalarVertexConstant_nonneg c)
      (rareReturn_tensorScalarVertex_bound c cut D n i j) (T n i j) (hT n hn i j)).1
  rw [rareReturn_ordered_physicalTensorScalarShell, ← physicalTensorScalarShell_smul_family]
  congr 1
  funext s
  by_cases hs : s = scalarTripleSpin
  · simp only [h, hs, ite_true, physicalTensorScalarFamily, physicalTensorScalarCoord,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← Finset.smul_sum]
    rw [smul_comm]
  · simp only [hs, ite_false, physicalTensorScalarFamily]
    change (0 : H.E →L[ℂ] SpinWave 3) = (-Complex.I) • 0
    exact (smul_zero (A := H.E →L[ℂ] SpinWave 3) (-Complex.I)).symm

/-- The scalar-to-mixed opening followed by the tensor-to-scalar branch
has the exact three-scalar addend of `rareReturn_ordered_tensorShellWave`.
The occupation projections act as identity on the selected rows. -/
theorem rareReturn_ordered_physicalTensorScalarPrefix_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (A B : Finset ℕ) {u : H.E}
    (hu : rareReturn_orderedOccupation S 1 u = u)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hf : rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f) :
    let v := rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A) u
    let y := rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalTensorScalarPrefix S c cut D B) v
    (S.wave 3 y =ᵐ[volume] ∑ ab ∈ A ×ˢ B, symmetrize (scalarDescendantWave c cut D ab.1 ab.2 f)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  exact rareReturn_ordered_physicalThreePrefix_wave S c cut D A B
    (rareReturn_ordered_physicalTensorScalarShell S c cut D)
    (fun ab => symmetrize (scalarDescendantWave c cut D ab.1 ab.2 f)) hu
    (fun ab _ => rareReturn_ordered_physicalTensorScalarDescendant_wave S c cut D ab.1 ab.2 u f hf)

end QG.Scalar.Fields
