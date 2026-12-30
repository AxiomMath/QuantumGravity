import QG.Scalar.Measurements.Stations.Writing.StationCopySlice
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
import QG.Scalar.Measurements.Stations.Recovery.StationDataSharp

/-! Equipment marginal of the deterministic band fold. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped InnerProductSpace
open private stationEquipmentCommute_iff stationEquipmentEntry_commute
  from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private patch_adjoint_commute_left from QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

/-- Bands apart from the tested band leave its equipment marginal unchanged. -/
theorem stationBandMarginal {c : Constants} {x : Realized c} {K Y : Hilbert}
    {α : Type} [Fintype α] (R : Split x.H K Y) (U : α → Unitary Y Y)
    (i : α) (B : Op K)
    (hApart : ∀ j, j ≠ i → StationEquipmentApart R (unitaryOp (U i)) (unitaryOp (U j)))
    (hLocal : ∀ j, j ≠ i → Commute (unitaryOp (U j)) (R.right.pull B)) :
    (Finset.univ : Finset α).toList.foldl (fun E j => stationVacuum x R
      (sandwich (unitaryOp (U j)) (R.right.pull E))) B =
      stationVacuum x R (sandwich (unitaryOp (U i)) (R.right.pull B)) := by
  let step (E : Op K) (j : α) :=
    stationVacuum x R (sandwich (unitaryOp (U j)) (R.right.pull E))
  have hFixed (j : α) (E : Op K) (h : Commute (unitaryOp (U j)) (R.right.pull E)) :
      step E j = E := by
    apply operatorDiag
    intro u
    simp only [step, stationVacuum, sandwichEntry]
    have hApply := DFunLike.congr_fun h.eq (R.pair x.o u)
    change U j (R.right.pull E (R.pair x.o u)) = R.right.pull E (U j (R.pair x.o u)) at hApply
    change ⟪U j (R.pair x.o u), R.right.pull E (U j (R.pair x.o u))⟫_ℂ = ⟪u, E u⟫_ℂ
    rw [← hApply, (U j).inner_map_map, R.second, R.inner,
      inner_self_eq_norm_sq_to_K, Cutoffs.vacuumNorm x.D]
    simp
  have hTransformed (j : α) (hji : j ≠ i) :
      Commute (unitaryOp (U j)) (R.right.pull (step B i)) := by
    have hTotal : Total (fun z : x.H.E => z) := (totalSpan _).mpr (by simp)
    apply (stationEquipmentCommute_iff R hTotal _ _).mpr
    intro u v
    let D := stationEquipmentEntry R (unitaryOp (U j)) u v
    have hLift {E : Op K} (hE : Commute D E) :
        Commute (R.right.pull D) (R.right.pull E) := by
      let S := Records.swapLegs R
      change S.left.pull D * S.left.pull E = S.left.pull E * S.left.pull D
      rw [stationLeft_mul, stationLeft_mul, hE.eq]
    have hUnitary : Commute (unitaryOp (U i)) (R.right.pull D) :=
      hApart j hji (R.right.pull D) (fun X => (Records.split_commute R X D).symm)
        (fun E hE => hLift (stationEquipmentEntry_commute R hE u v))
    have hB : Commute (R.right.pull B) (R.right.pull D) :=
      (hLift (stationEquipmentEntry_commute R (hLocal j hji) u v)).symm
    have hAdjoint := patch_adjoint_commute_left (U i) (R.right.pull D) hUnitary
    have hSandwich : Commute (sandwich (unitaryOp (U i)) (R.right.pull B)) (R.right.pull D) :=
      hAdjoint.mul_left (hB.mul_left hUnitary)
    exact (stationEquipmentEntry_commute R hSandwich x.o x.o).symm
  have hTail (l : List α) (hi : i ∉ l) : l.foldl step (step B i) = step B i := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hji : j ≠ i := fun h => hi (List.mem_cons.mpr (Or.inl h.symm))
      rw [List.foldl_cons, hFixed j _ (hTransformed j hji)]
      exact ih (fun h => hi (List.mem_cons.mpr (Or.inr h)))
  have hSingle (l : List α) (hl : l.Nodup) (hi : i ∈ l) :
      l.foldl step B = step B i := by
    induction l with
    | nil => exact False.elim (List.not_mem_nil hi)
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hi with h | h
      · subst j
        exact hTail l hj
      · have hji : j ≠ i := fun e => hj (e.symm ▸ h)
        rw [hFixed j B (hLocal j hji)]
        exact ih hl h
  exact hSingle _ (Finset.nodup_toList _) (by simp)

end QG.Scalar.Measurements.Stations
