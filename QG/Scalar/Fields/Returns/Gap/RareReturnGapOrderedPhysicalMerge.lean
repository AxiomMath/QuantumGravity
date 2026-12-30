import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening

/-! The physical adjoint on the mixed pair coordinates, including its
exact colour-prefix scalar wave and its carrier normalization. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private physicalPair physicalPair_preserving physicalLp_inverse
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates
open private physicalPairInsert physicalMixedOrdered
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening
open private orderedRaise_apply orderedRaise_adjoint_apply
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

private theorem physicalPairAdjoint (S : Sectors H) (i j : Axis)
    (g : Lp ℂ 2 (splitMeasure spectator)) :
    (spinCoord S 2 ![tt i j, sc]).adjoint (physicalPairInsert g) =
      (rareReturn_ordered_physicalPairCoord S i j).adjoint g := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  have h := physicalLp_inverse physicalPair physicalPair_preserving (spinCoord S 2 ![tt i j,sc] u)
  change physicalPairInsert (rareReturn_ordered_physicalPairCoord S i j u) = _ at h
  rw [← h, LinearIsometry.inner_map_map]

private theorem physicalOpeningShell_formula (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (u : H.E) :
    rareReturn_ordered_physicalOpeningShell S c cut D n u =
      (Real.sqrt 2 : ℂ) • ∑ i : Axis, ∑ j : Axis,
        (rareReturn_ordered_physicalPairCoord S i j).adjoint
          (rareReturn_gapMixedBlock spectator c cut D n i j (rareReturn_ordered_physicalSingleCoord S u)) := by
  let F (a b : Component) :=
    (spinCoord S 2 ![a,b]).adjoint (physicalMixedOrdered S c cut D n ![a,b] u)
  have hF :
      (∑ s : Spins 2, (spinCoord S 2 s).adjoint (physicalMixedOrdered S c cut D n s u)) =
      ∑ v : Component × Component, F v.1 v.2 := by
    apply Fintype.sum_equiv (MeasurableEquiv.piFinTwo (fun _ => Component)).toEquiv
    intro s
    have h : ![s 0,s 1] = s := by funext k; fin_cases k <;> rfl
    dsimp only [F]
    erw [h]
  simp only [rareReturn_ordered_physicalOpeningShell, rareReturn_ordered_physicalLift,
    smul_apply, sum_apply, ContinuousLinearMap.comp_apply]
  rw [hF, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, F,
    Matrix.cons_val_zero, Matrix.cons_val_one, physicalMixedOrdered,
    zero_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_zero, add_zero, Finset.sum_const_zero, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact physicalPairAdjoint S i j _

private theorem physicalOpeningShell_operator (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) :
    rareReturn_ordered_physicalOpeningShell S c cut D n =
      (Real.sqrt 2 : ℂ) • ∑ i : Axis, ∑ j : Axis,
        (rareReturn_ordered_physicalPairCoord S i j).adjoint.comp
          ((rareReturn_gapMixedBlock spectator c cut D n i j).comp
            (rareReturn_ordered_physicalSingleCoord S)) := by
  ext u
  simpa only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply]
    using physicalOpeningShell_formula S c cut D n u

def rareReturn_ordered_physicalOpening (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A : Finset ℕ) : Op H :=
  ∑ n ∈ A, rareReturn_ordered_physicalOpeningShell S c cut D n

def rareReturn_ordered_physicalShearCoord (S : Sectors H) (u : H.E) (i j : Axis) :
    Lp ℂ 2 (splitMeasure spectator) :=
  (Real.sqrt 2 : ℂ) • rareReturn_ordered_physicalPairCoord S i j u

/-- The scalar output of the adjoint colour prefix with all shell and
spin contractions on the original Lebesgue measures. -/
theorem rareReturn_ordered_physicalMerge_eq (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A : Finset ℕ) (u : H.E) :
    (rareReturn_ordered_physicalOpening S c cut D A).adjoint u =
      (rareReturn_ordered_physicalSingleCoord S).adjoint
        (∑ i : Axis, ∑ j : Axis, ∑ n ∈ A,
          (rareReturn_gapMixedBlock spectator c cut D n i j).adjoint
            (rareReturn_ordered_physicalShearCoord S u i j)) := by
  let M (i j : Axis) (n : ℕ) :=
    (rareReturn_gapMixedBlock spectator c cut D n i j).adjoint
      (rareReturn_ordered_physicalShearCoord S u i j)
  have h (n : ℕ) :
      (rareReturn_ordered_physicalOpeningShell S c cut D n).adjoint u =
      (rareReturn_ordered_physicalSingleCoord S).adjoint (∑ i : Axis, ∑ j : Axis, M i j n) := by
    rw [physicalOpeningShell_operator, map_smulₛₗ]
    simp only [Complex.conj_ofReal, map_sum, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, M, rareReturn_ordered_physicalShearCoord, map_smul,
      Finset.smul_sum]
  let P := (rareReturn_ordered_physicalSingleCoord S).adjoint
  change (rareReturn_ordered_physicalOpening S c cut D A).adjoint u =
    P (∑ i : Axis, ∑ j : Axis, ∑ n ∈ A, M i j n)
  calc
    _ = ∑ n ∈ A, (rareReturn_ordered_physicalOpeningShell S c cut D n).adjoint u := by
      simp only [rareReturn_ordered_physicalOpening, map_sum, sum_apply]
    _ = ∑ n ∈ A, P (∑ i : Axis, ∑ j : Axis, M i j n) :=
      Finset.sum_congr rfl fun n _ => h n
    _ = P (∑ n ∈ A, ∑ i : Axis, ∑ j : Axis, M i j n) := (map_sum P _ _).symm
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Identify both scalar contraction wave premises from the bounded
opening rows alone. The input must lie in occupation two. -/
theorem rareReturn_ordered_physicalMerge_wave (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A : Finset ℕ) {u : H.E}
    (hu : rareReturn_orderedOccupation S 2 u = u) :
    let v := (rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A)).adjoint u
    let F := ∑ i : Axis, ∑ j : Axis, ∑ n ∈ A,
      (rareReturn_gapMixedBlock spectator c cut D n i j).adjoint
        (rareReturn_ordered_physicalShearCoord S u i j)
    (S.wave 1 v =ᵐ[volume] fun k s => if s = (fun _ => sc) then F (k 0,()) else 0) ∧
    ∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0 := by
  intro v F
  obtain ⟨h,h₀⟩ := rareReturn_ordered_physicalSingleAdjoint_wave S F
  have hEq : v = (rareReturn_ordered_physicalSingleCoord S).adjoint F := by
    dsimp only [v]
    rw [orderedRaise_adjoint_apply, hu, rareReturn_ordered_physicalMerge_eq]
    exact rareReturn_ordered_physical_pure S 1 h₀
  exact ⟨hEq ▸ h, hEq ▸ h₀⟩

end QG.Scalar.Fields
