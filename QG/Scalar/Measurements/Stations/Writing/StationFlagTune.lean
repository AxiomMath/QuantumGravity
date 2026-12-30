import QG.Scalar.Measurements.Stations.Writing.StationFlag

/-! Retune one installed false slot, with exact actions in both descriptions
of the common equipment. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Witness QG.Spectral QG.Recognition
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)

set_option autoImplicit false

variable {ι Key Group Slot : Type}

/-- Swap the two indicated slots at one active group. -/
def stationSlotSwap (i : Group) (nominal out : Slot) : (Group → Slot) ≃ (Group → Slot) where
  toFun s j := if j = i then Equiv.swap nominal out (s j) else s j
  invFun s j := if j = i then Equiv.swap nominal out (s j) else s j
  left_inv s := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  right_inv s := by
    funext j
    by_cases hj : j = i <;> simp [hj]

theorem stationSlotSwap_apply (i j : Group) (nominal out : Slot) (s : Group → Slot) :
    stationSlotSwap i nominal out s j =
      if j = i then Equiv.swap nominal out (s j) else s j := rfl

variable [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]

/-- The bit-conditioned permutation of the slot register. -/
def stationSlotTune (i : Group) (nominal out : Slot) (y : Bool) :
    Unitary (Register (Group → Slot)) (Register (Group → Slot)) :=
  if y then LinearIsometryEquiv.refl ℂ _
  else stationBasisRelabel (stationRegisterBasis (Group → Slot))
    (stationRegisterBasis (Group → Slot)) (stationSlotSwap i nominal out)

theorem stationSlotTune_ket (i : Group) (nominal out : Slot) (y : Bool) (s : Group → Slot) :
    stationSlotTune i nominal out y (ket s) = ket (if y then s else stationSlotSwap i nominal out s) := by
  cases y
  · change stationBasisRelabel (stationRegisterBasis (Group → Slot)) (stationRegisterBasis (Group → Slot))
      (stationSlotSwap i nominal out) (ket s) = ket (stationSlotSwap i nominal out s)
    rw [← stationRegisterBasis_ket s, stationBasisRelabel_apply, stationRegisterBasis_ket]
  · rfl

/-- Retuning acts on one charge factor and leaves the entire remaining
equipment as it is. -/
def stationEquipmentTune (key : Group → Key) (i : Group) (nominal out : Slot) :
    Unitary (StationEquipment ι Key Group Slot) (StationEquipment ι Key Group Slot) :=
  splitUnitary (stationBatteryFlagSplit key i) (stationFlagRotation nominal out)
    (LinearIsometryEquiv.refl ℂ _)

omit [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] in
private theorem stationFlagParts_tune (key : Group → Key) (i : Group) (nominal out : Slot)
    (p : StationBatteryTag ι Key Group Slot) :
    stationFlagParts key i
      (p.1, if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2) =
      (Equiv.swap (false, nominal) (false, out) (p.1.2 (key i), p.2 i),
        (stationFlagParts key i p).2) := by
  apply Prod.ext
  · change (p.1.2 (key i),
      (if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2) i) = _
    cases hy : p.1.2 (key i)
    · simp only [Bool.false_eq_true, ite_false, stationSlotSwap_apply, ite_true]
      by_cases hn : p.2 i = nominal
      · simp [hn]
      · by_cases ho : p.2 i = out
        · simp [ho]
        · have hn' : (false, p.2 i) ≠ (false, nominal) := fun h => hn (congrArg Prod.snd h)
          have ho' : (false, p.2 i) ≠ (false, out) := fun h => ho (congrArg Prod.snd h)
          rw [Equiv.swap_apply_of_ne_of_ne hn ho, Equiv.swap_apply_of_ne_of_ne hn' ho']
    · simp only [ite_true]
      rw [Equiv.swap_apply_of_ne_of_ne] <;> simp
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext j
        change (if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2) j = p.2 j
        split
        · rfl
        · exact (stationSlotSwap_apply i j nominal out p.2).trans (ite_eq_right j.property)

theorem stationEquipmentTune_basis (key : Group → Key) (i : Group) (nominal out : Slot)
    (p : StationBatteryTag ι Key Group Slot) :
    stationEquipmentTune key i nominal out (stationEquipmentBasis ι Key Group Slot p) =
      stationEquipmentBasis ι Key Group Slot
        (p.1, if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2) := by
  let J := stationBatteryFlagSplit (ι := ι) (Slot := Slot) key i
  have hp := stationBatteryFlagSplit_pair key i p
  have hq := stationBatteryFlagSplit_pair key i
    (p.1, if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2)
  have he := stationFlagParts_tune key i nominal out p
  nth_rw 1 [← hp]
  rw [stationEquipmentTune, splitUnitary_pair, stationFlagRotation_ket]
  change J.pair (ket (Equiv.swap (false, nominal) (false, out) (p.1.2 (key i), p.2 i)))
    (stationCountBasis _ (stationFlagParts key i p).2) = _
  have h1 : (p.1.2 (key i), (if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2) i) =
      Equiv.swap (false, nominal) (false, out) (p.1.2 (key i), p.2 i) := congrArg Prod.fst he
  have h2 : (stationFlagParts key i
      (p.1, if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2)).2 =
      (stationFlagParts key i p).2 := by
    have hh := congrArg Prod.snd he
    exact hh
  rw [← h1, ← h2]
  exact hq

theorem stationEquipmentTune_column (key : Group → Key) (i : Group) (nominal out : Slot)
    (p : StationNumberTag ι Key) (v : (Register (Group → Slot)).E) :
    stationEquipmentTune key i nominal out ((stationEquipmentColumns ι Key Group Slot).V p v) =
      (stationEquipmentColumns ι Key Group Slot).V p (stationSlotTune i nominal out (p.2 (key i)) v) := by
  let V := (stationEquipmentColumns ι Key Group Slot).V p
  let U := stationEquipmentTune (ι := ι) key i nominal out
  let W := stationSlotTune i nominal out (p.2 (key i))
  refine DFunLike.congr_fun (onTotal (basisTotal (stationRegisterBasis (Group → Slot)))
    (T := (unitaryOp U).comp V.toContinuousLinearMap)
    (U := V.toContinuousLinearMap.comp (unitaryOp W)) ?_) v
  intro s
  rw [stationRegisterBasis_ket]
  change U (V (ket s)) = V (W (ket s))
  have hw : W (ket s) = ket (if p.2 (key i) then s else stationSlotSwap i nominal out s) :=
    stationSlotTune_ket i nominal out (p.2 (key i)) s
  have hv (r : Group → Slot) : V (ket r) = stationEquipmentBasis ι Key Group Slot (p, r) :=
    stationEquipmentColumns_ket p r
  rw [hw, hv, hv]
  exact stationEquipmentTune_basis key i nominal out (p, s)

variable {c : Constants} (x : Realized c) (D : StationBatteryData Group Slot)
  (key : Group → Key) {L : ℝ} (hL : 0 < L)

def stationBatteryTune (i : Group) (out : Slot) :
    Unitary (stationBatteryApparatus (ι := ι) x D key hL).H
      (stationBatteryApparatus (ι := ι) x D key hL).H :=
  splitUnitary (stationBatteryApparatus (ι := ι) x D key hL).split
    (LinearIsometryEquiv.refl ℂ _)
    (stationEquipmentTune key i (D.nominal i) out)

theorem stationBatteryTune_column (i : Group) (out : Slot)
    (v : x.H.E) (p : StationNumberTag ι Key) (u : (Register (Group → Slot)).E) :
    stationBatteryTune x D key hL i out
      ((stationBatteryApparatus (ι := ι) x D key hL).split.pair v ((stationEquipmentColumns ι Key Group Slot).V p u)) =
      (stationBatteryApparatus (ι := ι) x D key hL).split.pair v
        ((stationEquipmentColumns ι Key Group Slot).V p (stationSlotTune i (D.nominal i) out (p.2 (key i)) u)) := by
  rw [stationBatteryTune, splitUnitary_pair, stationEquipmentTune_column]
  rfl

end QG.Scalar.Measurements.Stations
