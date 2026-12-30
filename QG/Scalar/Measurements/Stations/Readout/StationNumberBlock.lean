import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorReceiver
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns

/-! Ordered products of selected number moves and their receiver matrix units. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false

def stationNumberBlock {ρ : Type} [Fintype ρ] {H : Hilbert}
    (D : ρ → ℕ → ℕ → Op H) (p q : ρ → ℕ) : Op H :=
  ((Finset.univ : Finset ρ).toList.map (fun i => D i (p i) (q i))).prod

theorem stationNumberBlock_apply {ρ ι : Type} [Fintype ρ] {H : Hilbert}
    (D : ρ → ℕ → ℕ → Op H) (e : ρ ↪ ι) (v : (ι → ℕ) → H.E)
    (h : ∀ i n m r, D i n m (v r) =
      if r (e i) = n then v (changeNumber r (e i) m) else 0)
    (p q : ρ → ℕ) (r : ι → ℕ) :
    stationNumberBlock D p q (v r) =
      if (stationNumberRestrict e r).1 = p then
        v ((stationNumberRestrict e).symm (q,(stationNumberRestrict e r).2)) else 0 := by
  let update (i : ρ) (a : ι → ℕ) := changeNumber a (e i) (q i)
  have hOutside (l : List ρ) (j : ι) (hj : ∀ i ∈ l, j ≠ e i) :
      l.foldr update r j = r j := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons]
      change changeNumber (l.foldr update r) (e i) (q i) j = r j
      rw [changeNumber, Function.update_of_ne (hj i List.mem_cons_self)]
      exact ih (fun d hd => hj d (List.mem_cons_of_mem _ hd))
  have hSelected (l : List ρ) (i : ρ) (hi : i ∈ l) :
      l.foldr update r (e i) = q i := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      rw [List.foldr_cons]
      change changeNumber (l.foldr update r) (e j) (q j) (e i) = q i
      by_cases hij : i = j
      · subst j
        rw [changeNumber, Function.update_self]
      · rw [changeNumber, Function.update_of_ne (fun he => hij (e.injective he))]
        exact ih ((List.mem_cons.mp hi).resolve_left hij)
  have hApply (l : List ρ) (hl : l.Nodup) :
      (l.map (fun i => D i (p i) (q i))).prod (v r) =
        if ∀ i ∈ l, r (e i) = p i then v (l.foldr update r) else 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl]
      by_cases ht : ∀ j ∈ l, r (e j) = p j
      · have hAt : l.foldr update r (e i) = r (e i) :=
          hOutside l (e i) (fun j hj he => hi (by rwa [e.injective he]))
        have hInput : (∀ j ∈ i :: l, r (e j) = p j) ↔ r (e i) = p i := by
          rw [List.forall_mem_cons]
          exact ⟨And.left, fun hHead => ⟨hHead,ht⟩⟩
        rw [ite_eq_left ht, h, hAt]
        simp only [hInput, List.foldr_cons, update]
      · have hFail : ¬ ∀ j ∈ i :: l, r (e j) = p j :=
          fun hAll => ht (fun j hj => hAll j (List.mem_cons_of_mem _ hj))
        rw [ite_eq_right ht, map_zero, ite_eq_right hFail]
  let ports := (Finset.univ : Finset ρ).toList
  have hMem (i : ρ) : i ∈ ports := Finset.mem_toList.mpr (Finset.mem_univ i)
  have hLabel : ports.foldr update r =
      (stationNumberRestrict e).symm (q,(stationNumberRestrict e r).2) := by
    apply (stationNumberRestrict e).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rw [stationNumberRestrict_selected]
      exact funext (fun i => hSelected ports i (hMem i))
    · simp only [stationNumberRestrict_other]
      exact funext (fun j => hOutside ports j.val (fun i _ he => j.property ⟨i, he.symm⟩))
  have hInput : (∀ i ∈ ports, r (e i) = p i) ↔ (stationNumberRestrict e r).1 = p := by
    rw [stationNumberRestrict_selected]
    exact ⟨fun hr => funext (fun i => hr i (hMem i)), fun hr i _ => congrFun hr i⟩
  change (ports.map (fun i => D i (p i) (q i))).prod (v r) = _
  rw [hApply ports (Finset.nodup_toList _), hLabel]
  simp only [hInput]

theorem stationReceiverBlock {N : ℕ} {k : Scale N} {A : Layout k} {Q : Mask}
    {H : Hilbert} (T : Columns H (RegisterIndex A))
    (F : StationColumnFactor T (survivorReceiverIndex A Q)) (p q : SurvivorPorts k Q → ℕ) :
    stationNumberBlock (fun i => stationNumberMove T (survivorWrittenPort A Q i)) p q =
      F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p)) := by
  apply onTotal (stationColumns_total T)
  rintro ⟨⟨r,y⟩,v⟩
  let R := stationNumberRestrict (survivorWrittenPort A Q)
  let e := survivorReceiverIndex A Q
  have hApply := stationNumberBlock_apply
    (fun i => stationNumberMove T (survivorWrittenPort A Q i))
    (survivorWrittenPort A Q) (fun a => T.V (a,y) v)
    (fun i n m a => stationNumberMove_apply T (survivorWrittenPort A Q i) n m a y v) p q r
  have hDest : e (R.symm (q,(R r).2),y) = (q,(e (r,y)).2) := by
    change ((R (R.symm (q,(R r).2))).1, (R (R.symm (q,(R r).2))).2, y) = (q,(R r).2,y)
    rw [R.apply_symm_apply]
  change stationNumberBlock (fun i => stationNumberMove T (survivorWrittenPort A Q i)) p q
      (T.V (r,y) v) = F.split.left.pull (outer (stationCountBasis _ q) (stationCountBasis _ p))
        (T.V (r,y) v)
  rw [hApply]
  conv_rhs =>
    rw [← F.column (r,y) v, F.split.first, outer, InnerProductSpace.rankOne_apply, stationBasis_inner]
  by_cases hp : (R r).1 = p
  · have hp' : p = (e (r,y)).1 := hp.symm
    rw [ite_eq_left hp, ite_eq_left hp', one_smul, ← F.column (R.symm (q,(R r).2),y) v]
    change F.split.pair (stationCountBasis _ (e (R.symm (q,(R r).2),y)).1)
      (F.restSplit.pair (stationCountBasis _ (e (R.symm (q,(R r).2),y)).2) v) = _
    rw [hDest]
  · have hp' : p ≠ (e (r,y)).1 := Ne.symm hp
    rw [ite_eq_right hp, ite_eq_right hp', zero_smul]
    exact ((pairWith F.split _).map_zero).symm

end QG.Scalar.Measurements.Stations
