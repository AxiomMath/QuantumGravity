import QG.Scalar.Measurements.Stations.Writing.StationFlagTests

/-! Assemble the physical programme and both exact directions of the level test. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical QG.Witness
open QG.Scalar.Integration (splitUnitary_pair)

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
variable {c : Constants} {x : Realized c} {D : StationBatteryData Group Slot}
  {key : Group → Key} {L : ℝ} {hL : 0 < L}
variable {w : Field x} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}

local notation "Lab" => stationBatteryApparatus (ι := ι) x D key hL
local notation "Stock" => stationBatteryColumns (ι := ι) x D key hL
local notation "Tags" => StationBatteryTag ι Key Group Slot
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

omit [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] in
private theorem stationExchangeLabel (out : Slot) (b : Bool) (a : ι → ℕ) (p : Tags) :
    (!b, Equiv.swap (D.nominal i) out (D.nominal i)) =
      ((stationProgramTag I key i (D.nominal i) out a p).1.2 (key i),
        (stationProgramTag I key i (D.nominal i) out a p).2 i) ↔
    (b, D.nominal i) = (p.1.2 (key i), p.2 i) := by
  simp [stationProgramTag, stationExchangeTag, FlagStock.flip, stationSlotSwap_apply]
  intro _
  rw [eq_comm (a := out), Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm (a := D.nominal i)]

omit [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] in
private theorem stationExchangeLabelBack (out : Slot) (a : ι → ℕ) (p : Tags) :
    (true, D.nominal i) = ((stationProgramTag I key i (D.nominal i) out a p).1.2 (key i),
        (stationProgramTag I key i (D.nominal i) out a p).2 i) ↔
    (false, out) = (p.1.2 (key i), p.2 i) := by
  simp only [stationProgramTag, stationExchangeTag, FlagStock.flip, Function.update_self,
    stationSlotSwap_apply, ite_true, Prod.mk.injEq, eq_comm (a := true), Bool.not_eq_true']
  rw [eq_comm (a := D.nominal i), Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm (a := out)]
  rw [eq_comm (a := false)]

private theorem stationProgram_levels (hinj : Function.Injective key) (out : Slot) (op : Op (Lab).H)
    (action : ∀ a (v : T.rem.E) p, ∃ u : x.H.E,
      op ((Lab).split.pair (T.V a v) (Basis p)) =
        (Lab).split.pair u (Basis (stationProgramTag I key i (D.nominal i) out a p))) :
    StationFlags.ChangesLevel (stationBatteryFlag x D key hL hinj i)
      (stationBatteryExit x D key hL hinj i out) op := by
  apply stationChangesLevel_of_intertwine hinj
  · apply stationLevelIndicator_intertwine (T := T) _ _ _ _ action
    intro a p
    simpa only [Bool.not_true, Equiv.swap_apply_left] using
      (stationExchangeLabel (I := I) (D := D) (key := key) (i := i) out true a p)
  · apply stationLevelIndicator_intertwine (T := T) _ _ _ _ action
    exact stationExchangeLabelBack out

variable (X : StationBatteryExchange x D key hL T I i cap)

private theorem stationBattery_nominal_action (a : ι → ℕ) (v : T.rem.E) (p : Tags) :
    X.sharp ((Lab).split.pair (T.V a v) (Basis p)) =
      (Lab).split.pair (T.V (maskReplace a p.1.1 I) v)
        (Basis (stationProgramTag I key i (D.nominal i) (D.nominal i) a p)) := by
  rw [stationBatterySharp_basis X]
  have hs : stationSlotSwap i (D.nominal i) (D.nominal i) p.2 = p.2 := by
    funext j
    simp [stationSlotSwap_apply]
  simp only [stationProgramTag, stationExchangeTag, hs]

theorem stationBatteryNominal_levels (hinj : Function.Injective key) :
    StationFlags.ChangesLevel (stationBatteryFlag x D key hL hinj i)
      (stationBatteryExit x D key hL hinj i (D.nominal i)) (unitaryOp X.sharp) := by
  apply stationProgram_levels (T := T) (I := I) hinj
  exact fun a v p => ⟨_,stationBattery_nominal_action X a v p⟩

theorem stationBatteryNominalCut_levels (hinj : Function.Injective key) :
    StationFlags.ChangesLevel (stationBatteryFlag x D key hL hinj i)
      (stationBatteryExit x D key hL hinj i (D.nominal i)) X.cut := by
  apply stationProgram_levels (T := T) (I := I) hinj
  intro a v p
  rw [stationBatteryCut_basis X]
  split
  · exact ⟨_,stationBattery_nominal_action X a v p⟩
  · exact ⟨0, ((pairWith (Lab).split (Basis
      (stationProgramTag I key i (D.nominal i) (D.nominal i) a p))).map_zero).symm⟩

theorem stationBatteryRetuned_levels (hinj : Function.Injective key) (out : Slot) :
    StationFlags.ChangesLevel (stationBatteryFlag x D key hL hinj i)
      (stationBatteryExit x D key hL hinj i out)
      (pullOp (stationBatteryTune x D key hL i out).symm (unitaryOp X.sharp)) := by
  apply stationProgram_levels (T := T) (I := I) hinj
  intro a v p
  exact ⟨_, stationBatteryRetunedSharp_basis X out a v p⟩

theorem stationBatteryRetunedCut_levels (hinj : Function.Injective key) (out : Slot) :
    StationFlags.ChangesLevel (stationBatteryFlag x D key hL hinj i)
      (stationBatteryExit x D key hL hinj i out)
      (pullOp (stationBatteryTune x D key hL i out).symm X.cut) := by
  apply stationProgram_levels (T := T) (I := I) hinj
  intro a v p
  rw [stationBatteryRetunedCut_basis X]
  split
  · exact ⟨_, stationBatteryRetunedSharp_basis X out a v p⟩
  · exact ⟨0, ((pairWith (Lab).split (Basis (stationProgramTag I key i (D.nominal i) out a p))).map_zero).symm⟩

def stationBatteryProgram (hinj : Function.Injective key) (out : Slot) :
    StationFlags.ProgramFlip (Lab) (Stock) (stationBatteryFlag x D key hL hinj i) X.sharp X.cut
      (pullOp (stationBatteryTune x D key hL i out).symm X.cut) where
  out := stationBatteryExit x D key hL hinj i out
  nominal := stationBatteryExit x D key hL hinj i (D.nominal i)
  rotation := stationFlagRotation (D.nominal i) out
  rotationIncoming := by
    change stationFlagRotation (D.nominal i) out (stationFlagBasis Slot (true, D.nominal i)) =
      stationFlagBasis Slot (true, D.nominal i)
    rw [stationRegisterBasis_ket]
    exact stationFlagRotation_true ..
  rotationFinal := by
    change stationFlagRotation (D.nominal i) out (stationFlagBasis Slot (false, D.nominal i)) =
      stationFlagBasis Slot (false, out)
    rw [stationRegisterBasis_ket, stationRegisterBasis_ket]
    exact stationFlagRotation_final ..
  rotationRead := stationFlagRotation_read ..
  tune := stationBatteryTune x D key hL i out
  action := by
    intro a u v
    change stationBatteryTune x D key hL i out
      ((Lab).split.pair a ((stationBatteryFlagSplit key i).pair u v)) =
      (Lab).split.pair a ((stationBatteryFlagSplit key i).pair
        (stationFlagRotation (D.nominal i) out u) v)
    rw [stationBatteryTune, splitUnitary_pair, stationEquipmentTune, splitUnitary_pair]
    rfl
  incoming := stationBatteryTune_incoming hinj i out
  onColumns := ⟨stationSlotTune i (D.nominal i) out,
    fun v a y u => stationBatteryTune_column x D key hL i out v (a,y) u⟩
  nominalLevels := stationBatteryNominal_levels X hinj
  earlier := fun k _ B hB => stationBatteryTune_earlier i out k B hB
  cutLaw := rfl
  sharpLevels := stationBatteryRetuned_levels X hinj out
  cutLevels := stationBatteryRetunedCut_levels X hinj out

end QG.Scalar.Measurements.Stations
