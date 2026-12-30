import QG.Scalar.Measurements.Stations.Writing.StationBatteryBank
import QG.Scalar.Measurements.Stations.Writing.StationFlagAction

/-! Both number-cut tests on the actual programme bank, with its common spectator. -/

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
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

omit [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] in
private theorem stationSlotPattern_flip (hinj : Function.Injective key) (out : Group → Slot)
    (y : Key → Bool) :
    stationSlotSwap i (D.nominal i) (out i) (stationSlotPattern D key out y) =
      stationSlotPattern D key out (FlagStock.flip y (key i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    cases hy : y (key i) <;>
      simp [stationSlotSwap_apply, stationSlotPattern, FlagStock.flip, hy]
  · have hk : key j ≠ key i := fun h => hj (hinj h)
    simp [stationSlotSwap_apply, stationSlotPattern, FlagStock.flip, hj, Function.update_of_ne hk]

/-- The same spectator is carried through both the sharp exchange and its
joint incoming occupation cut. -/
theorem stationBatteryBank_exchange (X : StationBatteryExchange x D key hL T I i cap)
    (hinj : Function.Injective key) (out : Group → Slot) :
    (stationBatteryBank x D key hL hinj out).Exchange T I i cap
      (pullOp (stationBatteryTune x D key hL i (out i)).symm (unitaryOp X.sharp))
      (pullOp (stationBatteryTune x D key hL i (out i)).symm X.cut) := by
  let sharp := pullOp (stationBatteryTune x D key hL i (out i)).symm (unitaryOp X.sharp)
  let cut := pullOp (stationBatteryTune x D key hL i (out i)).symm X.cut
  have hPair (v : x.H.E) (z : ℂ) (u : (Lab).equipment.E) :
      (Lab).split.pair v (z • u) = z • (Lab).split.pair v u :=
    (pairWith (Records.swapLegs (Lab).split) v).map_smul z u
  constructor
  · intro y _ a b v z
    simp only [stationBatteryBank_column]
    change sharp ((Lab).split.pair (T.V a v) (z • Basis ((b, y), stationSlotPattern D key out y))) =
      (Lab).split.pair (T.V (maskReplace a b I) v)
        (z • Basis ((maskReplace b a I, FlagStock.flip y (key i)),
          stationSlotPattern D key out (FlagStock.flip y (key i))))
    rw [hPair, hPair, map_smul, stationBatteryRetunedSharp_basis X]
    simp only [stationProgramTag, stationExchangeTag, stationSlotPattern_flip hinj]
  · intro y _ a b v z
    simp only [stationBatteryBank_column]
    let p := ((b, y), stationSlotPattern D key out y)
    change cut ((Lab).split.pair (T.V a v) (z • Basis p)) =
      if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then
        sharp ((Lab).split.pair (T.V a v) (z • Basis p)) else 0
    rw [hPair, map_smul, map_smul, stationBatteryRetunedCut_basis X]
    split <;> simp [sharp]

/-- A writer uses the nominal slot at both levels, so its bank exchanges
under the original sharp unitary and cut. -/
theorem stationBatteryBank_nominalExchange (X : StationBatteryExchange x D key hL T I i cap)
    (hinj : Function.Injective key) :
    (stationBatteryBank x D key hL hinj D.nominal).Exchange T I i cap (unitaryOp X.sharp) X.cut := by
  have hColumn (n : ι → ℕ) (y : Key → Bool) (z :
      (stationBatteryIncoming (ι := ι) x D key hL).idle.E) :
      (stationBatteryBank x D key hL hinj D.nominal).column n y z =
        (stationBatteryColumns x D key hL).V (n, y) (z • ket D.nominal) := by
    rw [stationBatteryBank_column, map_smul, stationEquipmentColumns_ket]
    have hs : stationSlotPattern D key D.nominal y = D.nominal := by
      funext j
      simp [stationSlotPattern]
    rw [hs]
  constructor
  · intro y _ a b v z
    rw [hColumn, hColumn]
    exact X.sharpSpec a b y v (z • ket D.nominal)
  · intro y _ a b v z
    change X.cut ((Lab).split.pair (T.V a v)
      ((stationBatteryBank x D key hL hinj D.nominal).column b y z)) = _
    rw [hColumn]
    exact X.cutSpec a b y v (z • ket D.nominal)

end QG.Scalar.Measurements.Stations
