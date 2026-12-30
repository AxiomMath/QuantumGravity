import QG.Scalar.Measurements.Stations.Writing.StationFlagTune
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchange

/-! Exact sharp and cut actions on every installed slot and occupation. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical QG.Witness QG.Spectral QG.Recognition
open QG.Scalar.Integration (splitUnitary_pair)

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
variable {c : Constants} (x : Realized c) (D : StationBatteryData Group Slot)
  (key : Group → Key) {L : ℝ} (hL : 0 < L)

local notation "Lab" => stationBatteryApparatus (ι := ι) x D key hL
local notation "Stock" => stationBatteryColumns (ι := ι) x D key hL
local notation "Tags" => StationBatteryTag ι Key Group Slot
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

/-- Nominal sharp and cut operators on the same installed columns. -/
structure StationBatteryExchange {w : Field x} (T : OscFrame w ι) (I : Finset ι)
    (i : Group) (cap : ℕ) where
  sharp : Unitary (Lab).H (Lab).H
  sharpSpec : StationFlags.Sharp Lab T Stock I (key i) sharp
  cut : Op (Lab).H
  cutSelf : IsSelfAdjoint cut
  cutBound : ‖cut‖ ≤ 1
  cutSpec : ∀ a b y v u,
    let z := (Lab).split.pair (T.V a v) ((Stock).V (b,y) u)
    cut z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then sharp z else 0

def stationBatteryExchange {w : Field x} (T : OscFrame w ι) (I : Finset ι)
    (i : Group) (cap : ℕ) : StationBatteryExchange x D key hL T I i cap :=
  let U := (exists_stationSharp Lab T Stock I (key i)).choose
  let hU := (exists_stationSharp Lab T Stock I (key i)).choose_spec
  let proofCut := exists_stationExchangeCut Lab T Stock I (key i) U hU cap
  ⟨U, hU, proofCut.choose, proofCut.choose_spec.1,
    proofCut.choose_spec.2.1, proofCut.choose_spec.2.2⟩

/-- The nominal exchange toggles one bit, swaps the selected occupations,
and leaves the entire slot pattern untouched. -/
def stationExchangeTag (I : Finset ι) (key : Key) (a : ι → ℕ) (p : Tags) : Tags :=
  ((maskReplace p.1.1 a I, FlagStock.flip p.1.2 key), p.2)

def stationTuneTag (key : Group → Key) (i : Group) (nominal out : Slot) (p : Tags) : Tags :=
  (p.1, if p.1.2 (key i) then p.2 else stationSlotSwap i nominal out p.2)

def stationProgramTag (I : Finset ι) (key : Group → Key) (i : Group)
    (nominal out : Slot) (a : ι → ℕ) (p : Tags) : Tags :=
  ((stationExchangeTag I (key i) a p).1, stationSlotSwap i nominal out p.2)

omit [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] in
private theorem stationTuneTag_involutive (i : Group) (nominal out : Slot) :
    Function.Involutive (stationTuneTag (ι := ι) key i nominal out) := by
  intro p
  have hs : stationSlotSwap i nominal out (stationSlotSwap i nominal out p.2) = p.2 := by
    funext j
    by_cases hj : j = i <;> simp [stationSlotSwap_apply, hj, Equiv.swap_apply_self]
  cases hy : p.1.2 (key i) <;> simp [stationTuneTag, hy, hs]

theorem stationBatteryTune_basis (i : Group) (out : Slot) (v : x.H.E) (p : Tags) :
    stationBatteryTune x D key hL i out ((Lab).split.pair v (Basis p)) =
      (Lab).split.pair v (Basis (stationTuneTag key i (D.nominal i) out p)) := by
  rw [stationBatteryTune, splitUnitary_pair, stationEquipmentTune_basis]
  rfl

theorem stationBatteryTune_invBasis (i : Group) (out : Slot) (v : x.H.E) (p : Tags) :
    (stationBatteryTune x D key hL i out).symm ((Lab).split.pair v (Basis p)) =
      (Lab).split.pair v (Basis (stationTuneTag key i (D.nominal i) out p)) := by
  apply (stationBatteryTune x D key hL i out).symm_apply_eq.mpr
  rw [stationBatteryTune_basis, stationTuneTag_involutive]

variable {x D key hL}
variable {w : Field x} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}
variable (X : StationBatteryExchange x D key hL T I i cap)

theorem stationBatterySharp_basis (a : ι → ℕ) (v : T.rem.E) (p : Tags) :
    X.sharp ((Lab).split.pair (T.V a v) (Basis p)) =
      (Lab).split.pair (T.V (maskReplace a p.1.1 I) v) (Basis (stationExchangeTag I (key i) a p)) := by
  have h := X.sharpSpec a p.1.1 p.1.2 v (ket p.2)
  change X.sharp ((Lab).split.pair (T.V a v) ((stationEquipmentColumns ι Key Group Slot).V p.1 (ket p.2))) =
    (Lab).split.pair (T.V (maskReplace a p.1.1 I) v)
      ((stationEquipmentColumns ι Key Group Slot).V (stationExchangeTag I (key i) a p).1 (ket p.2)) at h
  rwa [stationEquipmentColumns_ket, stationEquipmentColumns_ket] at h

theorem stationBatteryCut_basis (a : ι → ℕ) (v : T.rem.E) (p : Tags) :
    X.cut ((Lab).split.pair (T.V a v) (Basis p)) =
      if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, p.1.1 j) ≤ cap then
        X.sharp ((Lab).split.pair (T.V a v) (Basis p)) else 0 := by
  have h := X.cutSpec a p.1.1 p.1.2 v (ket p.2)
  let z := (Lab).split.pair (T.V a v) ((stationEquipmentColumns ι Key Group Slot).V p.1 (ket p.2))
  change X.cut z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, p.1.1 j) ≤ cap then X.sharp z else 0 at h
  dsimp only [z] at h
  rwa [stationEquipmentColumns_ket] at h

omit [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] in
private theorem stationProgramTag_eq (out : Slot) (a : ι → ℕ) (p : Tags) :
    stationTuneTag key i (D.nominal i) out
      (stationExchangeTag I (key i) a (stationTuneTag key i (D.nominal i) out p)) =
      stationProgramTag I key i (D.nominal i) out a p := by
  cases hy : p.1.2 (key i) <;> simp [stationProgramTag, stationTuneTag, stationExchangeTag,
    FlagStock.flip, hy]

theorem stationBatteryRetunedSharp_basis (out : Slot) (a : ι → ℕ) (v : T.rem.E) (p : Tags) :
    pullOp (stationBatteryTune x D key hL i out).symm (unitaryOp X.sharp)
      ((Lab).split.pair (T.V a v) (Basis p)) =
      (Lab).split.pair (T.V (maskReplace a p.1.1 I) v) (Basis (stationProgramTag I key i (D.nominal i) out a p)) := by
  change stationBatteryTune x D key hL i out
    (X.sharp ((stationBatteryTune x D key hL i out).symm _)) = _
  rw [stationBatteryTune_invBasis, stationBatterySharp_basis, stationBatteryTune_basis, stationProgramTag_eq]
  rfl

theorem stationBatteryRetunedCut_basis (out : Slot) (a : ι → ℕ) (v : T.rem.E) (p : Tags) :
    pullOp (stationBatteryTune x D key hL i out).symm X.cut
      ((Lab).split.pair (T.V a v) (Basis p)) =
      if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, p.1.1 j) ≤ cap then
        pullOp (stationBatteryTune x D key hL i out).symm (unitaryOp X.sharp)
          ((Lab).split.pair (T.V a v) (Basis p)) else 0 := by
  change stationBatteryTune x D key hL i out
    (X.cut ((stationBatteryTune x D key hL i out).symm _)) =
      if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, p.1.1 j) ≤ cap then
        stationBatteryTune x D key hL i out (X.sharp ((stationBatteryTune x D key hL i out).symm _))
      else 0
  rw [stationBatteryTune_invBasis, stationBatteryCut_basis]
  change stationBatteryTune x D key hL i out (if (∑ j ∈ I, a j) ≤ cap ∧
      (∑ j ∈ I, p.1.1 j) ≤ cap then _ else 0) = _
  split <;> simp

end QG.Scalar.Measurements.Stations
