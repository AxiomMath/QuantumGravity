import QG.Scalar.Measurements.Stations.Writing.StationFlagProgram

/-! The nominal and programmed operators preserve both levels of every other flag. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical QG.Witness

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
variable {c : Constants} {x : Realized c} {D : StationBatteryData Group Slot}
  {key : Group → Key} {L : ℝ} {hL : 0 < L}
variable {w : Field x} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}

local notation "Lab" => stationBatteryApparatus (ι := ι) x D key hL
local notation "Tags" => StationBatteryTag ι Key Group Slot
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

private theorem stationPreservesOther_of_action (hinj : Function.Injective key) (out : Group → Slot)
    (op : Op (Lab).H) (tag : (ι → ℕ) → Tags → Tags)
    (action : ∀ a (v : T.rem.E) p, ∃ u : x.H.E,
      op ((Lab).split.pair (T.V a v) (Basis p)) = (Lab).split.pair u (Basis (tag a p)))
    (label : ∀ j ≠ i, ∀ a p, ((tag a p).1.2 (key j), (tag a p).2 j) = (p.1.2 (key j), p.2 j)) :
    FlagStock.PreservesOther (fun j => stationBatteryFlag (ι := ι) x D key hL hinj j)
      (fun j => stationBatteryExit x D key hL hinj j (out j)) i op := by
  intro j hj
  have commutes (q : Bool × Slot) : Commute op (stationLevelIndicator (ι := ι) x D key hL j q) :=
    (stationLevelIndicator_intertwine (T := T) j q q tag action fun a p => by rw [label j hj a p]).symm
  constructor
  · rw [stationIncomingIndicator_eq]
    exact commutes _
  · rw [stationExitIndicator_eq]
    exact commutes _

variable (X : StationBatteryExchange x D key hL T I i cap)

/-- All five operators in the reader test, with arbitrary levels chosen on
other groups. The writer uses the first two operators of the same list. -/
theorem stationBatteryFlag_preserved (hinj : Function.Injective key) (s : Slot)
    (out : Group → Slot) (op : Op (Lab).H)
    (hop : op ∈ [unitaryOp X.sharp, X.cut, unitaryOp (stationBatteryTune x D key hL i s),
      pullOp (stationBatteryTune x D key hL i s).symm (unitaryOp X.sharp),
      pullOp (stationBatteryTune x D key hL i s).symm X.cut]) :
    FlagStock.PreservesOther (fun j => stationBatteryFlag (ι := ι) x D key hL hinj j)
      (fun j => stationBatteryExit x D key hL hinj j (out j)) i op := by
  let nominal := stationExchangeTag (Group := Group) (Slot := Slot) I (key i)
  let retuned := stationProgramTag I key i (D.nominal i) s
  have hNominal j (hj : j ≠ i) (a : ι → ℕ) (p : Tags) :
      ((nominal a p).1.2 (key j), (nominal a p).2 j) = (p.1.2 (key j), p.2 j) := by
    have hk : key j ≠ key i := fun h => hj (hinj h)
    simp [nominal, stationExchangeTag, FlagStock.flip, Function.update_of_ne hk]
  have hRetuned j (hj : j ≠ i) (a : ι → ℕ) (p : Tags) :
      ((retuned a p).1.2 (key j), (retuned a p).2 j) = (p.1.2 (key j), p.2 j) := by
    have hk : key j ≠ key i := fun h => hj (hinj h)
    simp [retuned, stationProgramTag, stationExchangeTag, FlagStock.flip,
      Function.update_of_ne hk, stationSlotSwap_apply, hj]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl
  · exact stationPreservesOther_of_action (T := T) hinj out _ nominal
      (fun a v p => ⟨_, stationBatterySharp_basis X a v p⟩) hNominal
  · apply stationPreservesOther_of_action (T := T) hinj out _ nominal _ hNominal
    intro a v p
    rw [stationBatteryCut_basis X]
    split
    · exact ⟨_, stationBatterySharp_basis X a v p⟩
    · exact ⟨0, ((pairWith (Lab).split (Basis (nominal a p))).map_zero).symm⟩
  · apply stationPreservesOther_of_action (T := T) hinj out _
      (fun _ => stationTuneTag key i (D.nominal i) s)
    · intro a v p
      exact ⟨T.V a v, stationBatteryTune_basis x D key hL i s (T.V a v) p⟩
    · intro j hj a p
      cases hy : p.1.2 (key i) <;> simp [stationTuneTag, hy, stationSlotSwap_apply, hj]
  · exact stationPreservesOther_of_action (T := T) hinj out _ retuned
      (fun a v p => ⟨_, stationBatteryRetunedSharp_basis X s a v p⟩) hRetuned
  · apply stationPreservesOther_of_action (T := T) hinj out _ retuned _ hRetuned
    intro a v p
    rw [stationBatteryRetunedCut_basis X]
    split
    · exact ⟨_, stationBatteryRetunedSharp_basis X s a v p⟩
    · exact ⟨0, ((pairWith (Lab).split (Basis (retuned a p))).map_zero).symm⟩

end QG.Scalar.Measurements.Stations
