import QG.Scalar.Measurements.Stations.Readout.StationPairIndex

/-! Countable band matrix units act by replacing one selected number-and-flag label. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationRows

set_option autoImplicit false

def stationPairSplit (α : Type) [Countable α] {n : ℕ} (j : Fin n) :
    Split (StationCountRegister α) (StationCountRegister ({t : Fin n // t ≠ j} → α))
      (StationCountRegister (Fin n → α)) :=
  stationBasisSplit (stationCountBasis _) (stationCountBasis _) (stationCountBasis _)
    (Equiv.funSplitAt j α).symm

def stationPairUnit {α : Type} [Countable α] {n : ℕ} (j : Fin n) (a b : α) :=
  (stationPairSplit α j).left.pull (outer (stationCountBasis _ a) (stationCountBasis _ b))

variable {α : Type} [Countable α] {n : ℕ}

theorem stationPairUnit_apply (j : Fin n) (a b : α) (v : Fin n → α) :
    stationPairUnit j a b (stationCountBasis _ v) =
      if v j = b then stationCountBasis _ (Function.update v j a) else 0 := by
  let J := stationPairSplit α j
  have hPair (p : Fin n → α) :
      J.pair (stationCountBasis _ (p j)) (stationCountBasis _ (fun t : {t : Fin n // t ≠ j} => p t)) =
        stationCountBasis _ p := by
    change (stationBasisSplit _ _ _ (Equiv.funSplitAt j α).symm).pair _ _ = _
    rw [stationBasisSplit_pair]
    exact congrArg (stationCountBasis _) ((Equiv.funSplitAt j α).symm_apply_apply p)
  change J.left.pull (outer (stationCountBasis _ a) (stationCountBasis _ b)) (stationCountBasis _ v) = _
  nth_rw 1 [← hPair v]
  rw [J.first, outer, InnerProductSpace.rankOne_apply, stationBasis_inner]
  by_cases h : v j = b
  · rw [ite_eq_left h, ite_eq_left h.symm, one_smul]
    have hOther : (fun t : {t : Fin n // t ≠ j} => Function.update v j a t) =
        (fun t : {t : Fin n // t ≠ j} => v t) :=
      funext fun t => Function.update_of_ne t.property a v
    simpa only [Function.update_self, hOther] using hPair (Function.update v j a)
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_smul]
    exact (pairWith J _).map_zero

private theorem stationPairUnits_list (a b v : Fin n → α) (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun j => stationPairUnit j (a j) (b j)).prod (stationCountBasis _ v) =
      if ∀ j ∈ l, v j = b j then
        stationCountBasis _ (fun j => if j ∈ l then a j else v j) else 0 := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl]
    by_cases hTail : ∀ j ∈ l, v j = b j
    · rw [ite_eq_left hTail, stationPairUnit_apply]
      simp only [hr, ite_false]
      by_cases hHead : v r = b r
      · have hAll : ∀ q ∈ r :: l, v q = b q := List.forall_mem_cons.mpr ⟨hHead,hTail⟩
        rw [ite_eq_left hHead, ite_eq_left hAll]
        apply congrArg (stationCountBasis _)
        funext q
        by_cases hq : q = r
        · subst q
          simp
        · simp [hq]
      · have hAll : ¬∀ q ∈ r :: l, v q = b q :=
          fun hAll => hHead (List.forall_mem_cons.mp hAll).1
        rw [ite_eq_right hHead, ite_eq_right hAll]
    · rw [ite_eq_right hTail, map_zero]
      exact (ite_eq_right (fun hAll => hTail fun j hj => hAll j (List.mem_cons_of_mem _ hj))).symm

theorem stationPairUnits (a b : Fin n → α) :
    ((Finset.univ : Finset (Fin n)).toList.map fun j => stationPairUnit j (a j) (b j)).prod =
      outer (stationCountBasis _ a) (stationCountBasis _ b) := by
  apply onTotal (basisTotal (stationCountBasis (Fin n → α)))
  intro v
  rw [stationPairUnits_list a b v _ (Finset.nodup_toList _), outer,
    InnerProductSpace.rankOne_apply, stationBasis_inner]
  simp only [Finset.mem_toList, Finset.mem_univ, true_implies, ite_true]
  by_cases h : b = v
  · have hv : ∀ j, v j = b j := fun j => congrFun h.symm j
    rw [ite_eq_left hv, ite_eq_left h, one_smul]
  · rw [ite_eq_right (fun hv => h (funext hv).symm), ite_eq_right h, zero_smul]

variable {N : ℕ} {k : Scale N}

def stationPairChange (A : Layout k) (Q : Mask) (j : Fin k.s) (a : StationPairLabel A Q)
    (v : RegisterIndex A) := (stationPairIndex A Q).symm
      (Function.update (stationPairPart A Q v) j a,(stationPairIndex A Q v).2)

private theorem stationPairChange_index (A : Layout k) (Q : Mask) (j : Fin k.s)
    (a : StationPairLabel A Q) (v : RegisterIndex A) :
    stationPairIndex A Q (stationPairChange A Q j a v) =
      (Function.update (stationPairPart A Q v) j a,(stationPairIndex A Q v).2) :=
  (stationPairIndex A Q).apply_symm_apply _

private theorem stationPairChange_part (A : Layout k) (Q : Mask) (j : Fin k.s)
    (a : StationPairLabel A Q) (v : RegisterIndex A) :
    stationPairPart A Q (stationPairChange A Q j a v) = Function.update (stationPairPart A Q v) j a := by
  rw [← stationPairIndex_part, stationPairChange_index]

private theorem stationPairChange_untouched (A : Layout k) (Q : Mask) (j : Fin k.s)
    (a : StationPairLabel A Q) (v : RegisterIndex A) :
    receiverUntouched A Q (stationPairChange A Q j a v).1 v.1 (stationPairChange A Q j a v).2 v.2 := by
  have hRest := congrArg Prod.snd (stationPairChange_index A Q j a v)
  exact (stationPairIndex_rest A Q _ _ _ _).mp hRest

variable {A : Layout k} {Q : Mask} {H : Hilbert} {V : Columns H (RegisterIndex A)}

theorem stationPairUnit_column (F : StationColumnFactor V (stationPairIndex A Q))
    (j : Fin k.s) (a b : StationPairLabel A Q) (v : RegisterIndex A) (u : V.rem.E) :
    F.split.left.pull (stationPairUnit j a b) (V.V v u) =
      if stationPairPart A Q v j = b then V.V (stationPairChange A Q j a v) u else 0 := by
  rw [← F.column v u, F.split.first, stationPairIndex_part, stationPairUnit_apply]
  by_cases h : stationPairPart A Q v j = b
  · rw [ite_eq_left h, ite_eq_left h, ← F.column (stationPairChange A Q j a v) u,
      stationPairChange_index]
  · rw [ite_eq_right h, ite_eq_right h]
    exact (pairWith F.split _).map_zero

theorem stationPairChange_number (A : Layout k) (Q : Mask) (j : Fin k.s) (a : StationPairLabel A Q)
    (v : RegisterIndex A) (i : A.Ports) :
    (stationPairChange A Q j a v).1 i =
      if h : i.2.1 = j ∧ i.2.2 ∈ Q then a.1 (i.1,⟨i.2.2,h.2⟩) else v.1 i := by
  by_cases hi : i.2.2 ∈ Q
  · have hCoord := congrArg (fun p : StationPairLabel A Q => p.1 (i.1,⟨i.2.2,hi⟩))
      (congrFun (stationPairChange_part A Q j a v) i.2.1)
    change (stationPairChange A Q j a v).1 i =
      (Function.update (stationPairPart A Q v) j a i.2.1).1 (i.1,⟨i.2.2,hi⟩) at hCoord
    rw [hCoord]
    by_cases hj : i.2.1 = j
    · have hUpdate : Function.update (stationPairPart A Q v) j a i.2.1 = a := by
        rw [hj, Function.update_self]
      rw [dite_eq_left ⟨hj,hi⟩, hUpdate]
    · rw [dite_eq_right (fun h => hj h.1), Function.update_of_ne hj]
      rfl
  · rw [dite_eq_right (fun h => hi h.2)]
    exact (stationPairChange_untouched A Q j a v).1 i hi

theorem stationPairChange_flag (A : Layout k) (Q : Mask) (j : Fin k.s) (a : StationPairLabel A Q)
    (v : RegisterIndex A) (l : Fin k.s) (i : Fin 5) (r : Fin A.rows) :
    (stationPairChange A Q j a v).2 (l,some (i,r)) =
      if h : l = j ∧ i ∈ Q then a.2 (⟨i,h.2⟩,r) else v.2 (l,some (i,r)) := by
  by_cases hi : i ∈ Q
  · have hCoord := congrArg (fun p : StationPairLabel A Q => p.2 (⟨i,hi⟩,r))
      (congrFun (stationPairChange_part A Q j a v) l)
    change (stationPairChange A Q j a v).2 (l,some (i,r)) =
      (Function.update (stationPairPart A Q v) j a l).2 (⟨i,hi⟩,r) at hCoord
    rw [hCoord]
    by_cases hj : l = j
    · have hUpdate : Function.update (stationPairPart A Q v) j a l = a := by
        rw [hj, Function.update_self]
      rw [dite_eq_left ⟨hj,hi⟩, hUpdate]
    · rw [dite_eq_right (fun h => hj h.1), Function.update_of_ne hj]
      rfl
  · rw [dite_eq_right (fun h => hi h.2)]
    apply (stationPairChange_untouched A Q j a v).2
    intro d hd s he
    have hid : i = d := congrArg Prod.fst (Option.some.inj he)
    exact hi (hid.symm ▸ hd)

theorem stationPairChange_none (A : Layout k) (Q : Mask) (j : Fin k.s) (a : StationPairLabel A Q)
    (v : RegisterIndex A) (l : Fin k.s) :
    (stationPairChange A Q j a v).2 (l,none) = v.2 (l,none) :=
  (stationPairChange_untouched A Q j a v).2 (l,none) (fun _ _ _ h => by cases h)

end QG.Scalar.Measurements.Stations
