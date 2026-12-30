import QG.Scalar.Measurements.Stations.Recovery.StationBandMarginal

/-! The deterministic equipment fold on an ordered product of band-local tests. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped InnerProductSpace
open private slice slice_left slice_right from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationEquipmentCommute_iff stationEquipmentEntry_commute
  from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private patch_adjoint_commute_left from QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

/-- The band compressions transform each factor in place in the supplied test order. -/
theorem stationBandProductIdentity {c : Constants} {x : Realized c} {K Y : Hilbert}
    {α : Type} [Fintype α] (R : Split x.H K Y) (U : α → Unitary Y Y)
    (B : α → Op K)
    (hApart : ∀ i j, i ≠ j → StationEquipmentApart R (unitaryOp (U i)) (unitaryOp (U j)))
    (hLocal : ∀ i j, i ≠ j → Commute (unitaryOp (U j)) (R.right.pull (B i))) :
    let step := fun (E : Op K) (j : α) => stationVacuum x R
      (sandwich (unitaryOp (U j)) (R.right.pull E))
    ∀ l : List α, l.Nodup →
    (Finset.univ : Finset α).toList.foldl step (l.map B).prod =
      (l.map fun j => step (B j) j).prod := by
  intro step l hl
  let S := Records.swapLegs R
  have hOne (j : α) : step 1 j = 1 := by
    apply operatorDiag
    intro u
    simp only [step, stationVacuum, sandwichEntry, R.right.total, one_apply_eq_self]
    change ⟪U j (R.pair x.o u), U j (R.pair x.o u)⟫_ℂ = ⟪u, u⟫_ℂ
    rw [(U j).inner_map_map, R.inner, inner_self_eq_norm_sq_to_K, Cutoffs.vacuumNorm x.D]
    simp
  have hMulLeft (j : α) (E F : Op K)
      (h : Commute (unitaryOp (U j)) (S.left.pull E)) : step (E * F) j = E * step F j := by
    let A := unitaryOp (U j)
    have hSandwich : sandwich A (S.left.pull (E * F)) =
        S.left.pull E * sandwich A (S.left.pull F) := by
      rw [← stationLeft_mul]
      change A.adjoint * ((S.left.pull E * S.left.pull F) * A) =
        S.left.pull E * (A.adjoint * (S.left.pull F * A))
      have hAdjoint := patch_adjoint_commute_left (U j) (S.left.pull E) h
      rw [mul_assoc (S.left.pull E), ← mul_assoc A.adjoint, hAdjoint.eq, mul_assoc]
    change slice S (sandwich A (S.left.pull (E * F))) x.o x.o =
      E * slice S (sandwich A (S.left.pull F)) x.o x.o
    rw [hSandwich, slice_left]
  have hMulRight (j : α) (E F : Op K)
      (h : Commute (unitaryOp (U j)) (S.left.pull F)) : step (E * F) j = step E j * F := by
    let A := unitaryOp (U j)
    have hSandwich : sandwich A (S.left.pull (E * F)) =
        sandwich A (S.left.pull E) * S.left.pull F := by
      rw [← stationLeft_mul]
      change A.adjoint * ((S.left.pull E * S.left.pull F) * A) =
        (A.adjoint * (S.left.pull E * A)) * S.left.pull F
      rw [mul_assoc (S.left.pull E), ← h.eq, ← mul_assoc (S.left.pull E), ← mul_assoc A.adjoint]
    change slice S (sandwich A (S.left.pull (E * F))) x.o x.o =
      slice S (sandwich A (S.left.pull E)) x.o x.o * F
    rw [hSandwich, slice_right]
  have hTotal : Total (fun z : x.H.E => z) := (totalSpan _).mpr (by simp)
  have hTransformed (i j : α) (hij : i ≠ j) :
      Commute (unitaryOp (U j)) (S.left.pull (step (B i) i)) := by
    apply (stationEquipmentCommute_iff R hTotal _ _).mpr
    intro u v
    let D := stationEquipmentEntry R (unitaryOp (U j)) u v
    have hLift {E : Op K} (hE : Commute D E) :
        Commute (S.left.pull D) (S.left.pull E) := by
      change S.left.pull D * S.left.pull E = S.left.pull E * S.left.pull D
      rw [stationLeft_mul, stationLeft_mul, hE.eq]
    have hUnitary : Commute (unitaryOp (U i)) (S.left.pull D) :=
      hApart i j hij (S.left.pull D) (fun X => (Records.split_commute R X D).symm)
        (fun E hE => hLift (stationEquipmentEntry_commute R hE u v))
    have hB : Commute (S.left.pull (B i)) (S.left.pull D) :=
      (hLift (stationEquipmentEntry_commute R (hLocal i j hij) u v)).symm
    have hAdjoint := patch_adjoint_commute_left (U i) (S.left.pull D) hUnitary
    have hSandwich : Commute (sandwich (unitaryOp (U i)) (S.left.pull (B i))) (S.left.pull D) :=
      hAdjoint.mul_left (hB.mul_left hUnitary)
    exact (stationEquipmentEntry_commute R hSandwich x.o x.o).symm
  let tests (done : Finset α) (i : α) := if i ∈ done then step (B i) i else B i
  have hOther (done : Finset α) {i j : α} (hij : i ≠ j) :
      Commute (unitaryOp (U j)) (S.left.pull (tests done i)) := by
    unfold tests
    split
    · exact hTransformed i j hij
    · exact hLocal i j hij
  have hTestOther (done : Finset α) {i j : α} (hij : i ≠ j) :
      tests (insert j done) i = tests done i := by
    simp [tests, Finset.mem_insert, hij]
  have hLiftProduct (L : List (Op K)) : S.left.pull L.prod = (L.map S.left.pull).prod := by
    induction L with
    | nil => exact S.left.total
    | cons E L ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ← ih, stationLeft_mul]
  have hOtherProduct (done : Finset α) (j : α) (L : List α) (hj : j ∉ L) :
      Commute (unitaryOp (U j)) (S.left.pull (L.map (tests done)).prod) := by
    rw [hLiftProduct]
    apply Commute.list_prod_right
    intro E hE
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hE
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hF
    exact hOther done (fun hij => hj (hij ▸ hi))
  have hStep (done : Finset α) (j : α) (hj : j ∉ done) (L : List α) (hL : L.Nodup) :
      step (L.map (tests done)).prod j = (L.map (tests (insert j done))).prod := by
    induction L with
    | nil => exact hOne j
    | cons i L ih =>
      obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
      simp only [List.map_cons, List.prod_cons]
      by_cases hij : i = j
      · subst i
        have hBefore : tests done j = B j := ite_eq_right hj
        have hAfter : tests (insert j done) j = step (B j) j :=
          ite_eq_left (Finset.mem_insert_self j done)
        have hTail : L.map (tests (insert j done)) = L.map (tests done) := by
          apply List.map_congr_left
          intro i hiL
          exact hTestOther done (fun h => hi (h ▸ hiL))
        rw [hBefore, hAfter, hMulRight j _ _ (hOtherProduct done j L hi), hTail]
      · rw [hTestOther done hij, hMulLeft j _ _ (hOther done hij), ih hL]
  have hFold (todo : List α) (done : Finset α) (hTodo : todo.Nodup)
      (hDisjoint : ∀ j ∈ todo, j ∉ done) :
      todo.foldl step (l.map (tests done)).prod = (l.map (tests (done ∪ todo.toFinset))).prod := by
    induction todo generalizing done with
    | nil => simp
    | cons j rest ih =>
      obtain ⟨hjRest, hRest⟩ := List.nodup_cons.mp hTodo
      have hRestDisjoint (i : α) (hi : i ∈ rest) : i ∉ insert j done := by
        intro h
        rcases Finset.mem_insert.mp h with hij | hDone
        · exact hjRest (hij ▸ hi)
        · exact hDisjoint i (List.mem_cons_of_mem j hi) hDone
      have hUnion : insert j done ∪ rest.toFinset = done ∪ (j :: rest).toFinset := by
        ext i
        simp
      rw [List.foldl_cons, hStep done j (hDisjoint j (List.mem_cons_self)) l hl,
        ih (insert j done) hRest hRestDisjoint, hUnion]
  simpa [tests] using hFold (Finset.univ : Finset α).toList ∅ (Finset.nodup_toList _) (by simp)

end QG.Scalar.Measurements.Stations
