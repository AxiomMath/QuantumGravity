import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalSecondRows
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalarPrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalGenerator

/-! The remaining two-to-three branches after the literal energy and
square-energy averages, and their signed low generator. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private incidentMeasure splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private physicalMixedDaughterFamily physicalMixedSpectatorCoord
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private physicalTensorTensorFamily physicalTensorTensorBlock
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor
open private physicalTensorDaughterShell from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorDaughterPrefix
open private physicalTensorScalarShell_smul_family
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalarPrefix
open private splitToTriple scalarTripleSpin pairSpinLp from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation

private abbrev ShearBlock :=
  Lp ℂ 2 (incidentMeasure (volume : Measure Space3)) →L[ℂ]
    Lp ℂ 2 (splitMeasure (volume : Measure Space3))

variable {H : Hilbert}

private def physicalAveragedMixedDaughterFamily (S : Sectors H)
    (T : Axis → Axis → ShearBlock) (s : Spins 3) : H.E →L[ℂ] SpinWave 3 :=
  match s 0, s 1, s 2 with
  | .inl (l,m), .inr _, .inl (i,j) =>
    (2 * Real.sqrt 3 : ℂ) • splitToTriple.toContinuousLinearMap.comp
      ((T l m).comp (physicalMixedSpectatorCoord S i j))
  | _, _, _ => 0

private def physicalAveragedTensorTensorFamily (S : Sectors H)
    (T : Axis → Axis → Component → Component → ShearBlock) (s : Spins 3) :
    H.E →L[ℂ] SpinWave 3 :=
  if s 2 = sc then
    (2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis,
      splitToTriple.toContinuousLinearMap.comp ((T i j (s 0) (s 1)).comp (pairSpinLp S i j))
  else 0

def rareReturn_ordered_physicalAveragedTwoThree (S : Sectors H) (A : Finset ℕ)
    (Tm Ts : ℕ → Axis → Axis → ShearBlock)
    (Tt : ℕ → Axis → Axis → Component → Component → ShearBlock) : Op H :=
  (∑ n ∈ A, rareReturn_ordered_physicalLift S (physicalAveragedMixedDaughterFamily S (Tm n))) +
    ((∑ n ∈ A, rareReturn_ordered_physicalLift S (fun s : Spins 3 =>
        if s = scalarTripleSpin then
          (2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis,
            splitToTriple.toContinuousLinearMap.comp ((Ts n i j).comp (pairSpinLp S i j))
        else 0)) +
     (∑ n ∈ A, rareReturn_ordered_physicalLift S (physicalAveragedTensorTensorFamily S (Tt n))))

/-- The physical upward prefix after both literal spectral averages is
`-i` times the sum of all three unsigned occupation rows. The diagonal
energies and square energies in each kernel are those of the replaced
leg and the two daughters, with the graph spectator retained. -/
theorem rareReturn_ordered_physicalAveragedTwoThree_eq (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (A : Finset ℕ)
    (P : ∀ n, RareReturnOrderedShellAverages c D n)
    (Tm Ts : ℕ → Axis → Axis → ShearBlock)
    (Tt : ℕ → Axis → Axis → Component → Component → ShearBlock)
    (hm : ∀ n ∈ A, ∀ i j f, Tm n i j f =ᵐ[splitMeasure (volume : Measure Space3)] fun z =>
      rareReturn_ordered_shellAverage (P n) z.1
        (-Complex.I*rareReturn_gapMixedCoefficient c cut D n i j z.1) * f (z.1.1+z.1.2,z.2))
    (hs : ∀ n ∈ A, ∀ i j f, Ts n i j f =ᵐ[splitMeasure (volume : Measure Space3)] fun z =>
      rareReturn_ordered_shellAverage (P n) z.1
        (-Complex.I*rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) z.1) *
          f (z.1.1+z.1.2,z.2))
    (ht : ∀ n ∈ A, ∀ i j x y f, Tt n i j x y f =ᵐ[splitMeasure (volume : Measure Space3)] fun z =>
      rareReturn_ordered_shellAverage (P n) z.1
        (-Complex.I*rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorTensorScreened c i j x y) z.1) *
          f (z.1.1+z.1.2,z.2)) :
    rareReturn_ordered_physicalAveragedTwoThree S A Tm Ts Tt =
      (-Complex.I) • rareReturn_ordered_physicalTwoThree S c cut D A := by
  have hMixed (n : ℕ) (hn : n ∈ A) :
      rareReturn_ordered_physicalLift S (physicalAveragedMixedDaughterFamily S (Tm n)) =
      (-Complex.I) • rareReturn_ordered_physicalMixedDaughterShell S c cut D n := by
    have h (i j : Axis) := (rareReturn_ordered_physicalMixed_average (volume : Measure Space3)
      c cut D n i j (P n) (Tm n i j) (hm n hn i j)).1
    rw [rareReturn_ordered_physicalMixedDaughterShell, ← physicalTensorScalarShell_smul_family]
    congr 1
    funext s
    rcases h₀ : s 0 with ⟨l,m⟩ | x <;> rcases h₁ : s 1 with ⟨a,b⟩ | y <;>
      rcases h₂ : s 2 with ⟨i,j⟩ | z
    all_goals try
      simp only [physicalAveragedMixedDaughterFamily, physicalMixedDaughterFamily, h₀, h₁, h₂]
      change (0 : H.E →L[ℂ] SpinWave 3) = (-Complex.I) • 0
      exact (smul_zero (A := H.E →L[ℂ] SpinWave 3) (-Complex.I)).symm
    simp only [physicalAveragedMixedDaughterFamily, physicalMixedDaughterFamily, h₀, h₁, h₂, h,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    change (2 * Real.sqrt 3 : ℂ) • (-Complex.I) • _ = _
    exact smul_comm _ _ _
  have hTensor (n : ℕ) (hn : n ∈ A) :
      rareReturn_ordered_physicalLift S (physicalAveragedTensorTensorFamily S (Tt n)) =
      (-Complex.I) • rareReturn_ordered_physicalTensorTensorShell S c cut D n := by
    let hBound := rareReturn_tensorTensorScreened_bound c
    have h (i j : Axis) (x y : Component) :
        Tt n i j x y = (-Complex.I) • physicalTensorTensorBlock c cut D n i j x y :=
      (rareReturn_ordered_physicalVertex_average (volume : Measure Space3) c cut D n (P n)
        (rareReturn_tensorTensorScreened c i j x y)
        (rareReturn_tensorTensorScreened_measurable c i j x y)
        hBound.choose hBound.choose_spec.1 (hBound.choose_spec.2 cut D n i j x y)
        (Tt n i j x y) (ht n hn i j x y)).1
    rw [rareReturn_ordered_physicalTensorTensorShell, ← physicalTensorScalarShell_smul_family]
    congr 1
    funext s
    by_cases h₂ : s 2 = sc
    · simp only [physicalAveragedTensorTensorFamily, physicalTensorTensorFamily, ite_eq_left h₂, h,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← Finset.smul_sum]
      exact smul_comm _ _ _
    · simp only [physicalAveragedTensorTensorFamily, physicalTensorTensorFamily, ite_eq_right h₂]
      change (0 : H.E →L[ℂ] SpinWave 3) = (-Complex.I) • 0
      exact (smul_zero (A := H.E →L[ℂ] SpinWave 3) (-Complex.I)).symm
  rw [rareReturn_ordered_physicalAveragedTwoThree, rareReturn_ordered_physicalTwoThree,
    rareReturn_ordered_physicalMixedDaughterPrefix, rareReturn_ordered_physicalTensorDaughterPrefix]
  simp only [physicalTensorDaughterShell, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl hMixed
  · congr 1
    · simpa only [rareReturn_ordered_physicalTensorScalarPrefix, Finset.smul_sum] using
        rareReturn_ordered_physicalTensorScalarAveraged_eq S c cut D A P Ts hs
    · exact Finset.sum_congr rfl hTensor

end QG.Scalar.Fields
