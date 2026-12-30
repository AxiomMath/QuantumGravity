import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalSecondRows
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearInput

/-! Exact shear-pair wave supplier and consumption of ordered component
bounds on its original measure. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private scalarTripleSpin scalarOccupationOrdered scalarOccupation_ordered tensorScalarOccupationCoord
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private physicalTensorScalarFamily physicalTensorScalarCoord_apply
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private physicalTensorTensorFamily physicalTensorTensorFamily_ae physicalTensorTensorRow physicalTensorTensorRow_screen
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor
open private physicalMixedDaughterFamily physicalMixedDaughterFamily_ae physicalMixedDaughterRow physicalMixedDaughterRow_screen
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private tensorScreen_finset_sum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen
open private physicalTensorDaughterShell from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorDaughterPrefix
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

private theorem physicalOrdered_add (F G : Spins 3 → SpinWave 3)
    (hF : Ordered (fun k s => F s k)) (hG : Ordered (fun k s => G s k)) :
    Ordered (fun k s => (F s + G s) k) := by
  refine ⟨fun s => Lp.memLp _, ?_⟩
  have hA := ae_all_iff.mpr fun s : Spins 3 => Lp.coeFn_add (F s) (G s)
  filter_upwards [hA,hF.2,hG.2] with k h hs ht s d
  have he : (fun a => (F (Function.update s d a) + G (Function.update s d a)) k) =
      (fun a => F (Function.update s d a) k) + (fun a => G (Function.update s d a) k) :=
    funext fun a => h _
  rw [he]
  exact screen_add (hs s d) (ht s d)

def rareReturn_ordered_physicalShearFamily (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (s : Spins 3) : H.E →L[ℂ] SpinWave 3 :=
  physicalMixedDaughterFamily S c cut D n s +
    (physicalTensorScalarFamily S c cut D n s + physicalTensorTensorFamily S c cut D n s)

private theorem physicalShearFamily_ordered (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (b : H.E) :
    Ordered (fun k s => rareReturn_ordered_physicalShearFamily S c cut D n s b k) := by
  let F := physicalMixedDaughterFamily S c cut D n
  let G := physicalTensorScalarFamily S c cut D n
  let K := physicalTensorTensorFamily S c cut D n
  have hF : Ordered (fun k s => F s b k) := by
    refine ⟨fun _ => Lp.memLp _, ?_⟩
    filter_upwards [physicalMixedDaughterFamily_ae S c cut D n b,
      physicalMixedDaughterRow_screen S c cut D n b] with k hk h s d
    have he : (fun a => F (Function.update s d a) b k) =
        (fun a => physicalMixedDaughterRow S c cut D n b k (Function.update s d a)) :=
      funext fun a => congrFun hk (Function.update s d a)
    rw [he]
    exact h s d
  have hG : Ordered (fun k s => G s b k) := by
    have he (s : Spins 3) : G s b = scalarOccupationOrdered (tensorScalarOccupationCoord S c cut D n b) s := by
      by_cases hs : s = scalarTripleSpin <;>
        simp [G, physicalTensorScalarFamily, scalarOccupationOrdered, hs, physicalTensorScalarCoord_apply]
    simpa only [he] using scalarOccupation_ordered (tensorScalarOccupationCoord S c cut D n b)
  have hK : Ordered (fun k s => K s b k) := by
    refine ⟨fun _ => Lp.memLp _, (physicalTensorTensorFamily_ae S c cut D n b).mono fun k hk s d => ?_⟩
    have he : (fun a => K (Function.update s d a) b k) =
        (fun a => physicalTensorTensorRow S c cut D n b k (Function.update s d a)) :=
      funext fun a => congrFun hk (Function.update s d a)
    rw [he]
    exact physicalTensorTensorRow_screen S c cut D n b k s d
  simpa only [rareReturn_ordered_physicalShearFamily, add_apply, F, G, K] using
    physicalOrdered_add (fun s => F s b) (fun s => G s b + K s b) hF
      (physicalOrdered_add (fun s => G s b) (fun s => K s b) hG hK)

private theorem physicalShearLift_eq (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A : Finset ℕ) :
    rareReturn_ordered_physicalTwoThree S c cut D A =
      rareReturn_ordered_physicalLift S (fun s => ∑ n ∈ A,
        rareReturn_ordered_physicalShearFamily S c cut D n s) := by
  have hComp (s : Spins 3) (G : ℕ → H.E →L[ℂ] SpinWave 3) :
      (spinCoord S 3 s).adjoint.comp (∑ n ∈ A, G n) =
        ∑ n ∈ A, (spinCoord S 3 s).adjoint.comp (G n) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  simp only [rareReturn_ordered_physicalTwoThree, rareReturn_ordered_physicalMixedDaughterPrefix,
    rareReturn_ordered_physicalTensorDaughterPrefix, physicalTensorDaughterShell,
    rareReturn_ordered_physicalMixedDaughterShell, rareReturn_ordered_physicalTensorScalarShell,
    rareReturn_ordered_physicalTensorTensorShell, rareReturn_ordered_physicalLift,
    rareReturn_ordered_physicalShearFamily, hComp, ContinuousLinearMap.comp_add,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_comm
  · congr 1 <;> exact Finset.sum_comm

/-- Exact shear-pair upward wave of the bounded physical prefix. Its
ordered family consists of the two tensor-daughter branches and the
scalar-daughter branch with the old spectator retained. -/
theorem rareReturn_ordered_physicalShearUp_wave (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A : Finset ℕ) {b : H.E} (hb : rareReturn_orderedOccupation S 2 b = b) :
    let y := rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalTwoThree S c cut D A) b
    (S.wave 3 y =ᵐ[volume] symmetrize (fun k s =>
      (∑ n ∈ A, rareReturn_ordered_physicalShearFamily S c cut D n s b) k)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro y
  let F (s : Spins 3) := ∑ n ∈ A, rareReturn_ordered_physicalShearFamily S c cut D n s
  have hA := ae_all_iff.mpr fun s : Spins 3 => Lp.coeFn_fun_finsetSum A
    (fun n => rareReturn_ordered_physicalShearFamily S c cut D n s b)
  have hS := ae_all_iff.mpr fun n : ℕ => (physicalShearFamily_ordered S c cut D n b).2
  have hO : Ordered (fun k s => F s b k) := by
    refine ⟨fun _ => Lp.memLp _, ?_⟩
    filter_upwards [hA, hS] with k hk hs s d
    have he : (fun a => F (Function.update s d a) b k) =
        ∑ n ∈ A, fun a =>
          rareReturn_ordered_physicalShearFamily S c cut D n (Function.update s d a) b k := by
      funext a
      simp only [F, sum_apply, Finset.sum_apply]
      exact hk _
    rw [he]
    exact tensorScreen_finset_sum _ _ _ (fun n _ => hs n s d)
  obtain ⟨hw,h₀⟩ := rareReturn_ordered_physicalLift_wave S F b hO
  have hy : y = rareReturn_ordered_physicalLift S F b := by
    dsimp only [y]
    rw [orderedRaise_apply, hb, physicalShearLift_eq]
    simpa only [F] using (rareReturn_ordered_physical_pure S 3 h₀)
  rw [hy]
  simpa only [F, sum_apply] using And.intro hw h₀

end QG.Scalar.Fields
