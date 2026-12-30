import QG.Scalar.Measurements.Stations.Writing.StationProgramWait
import QG.Scalar.Measurements.Stations.Writing.StationWeylProjection

/-! The physical equipment wait leaves the pulse count projection fixed. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private StationBatteryExchange.equipmentWait from QG.Scalar.Measurements.Stations.Writing.StationProgramWait

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    {c : Constants} (x : Realized c) (D : StationBatteryData Group Slot)
    (key : Group → Key) {L : ℝ} (hL : 0 < L)

theorem stationPulseWaitCut (I : Finset ι) (cap : ℕ) (a s : ℝ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    let Q := lab.split.right.pull (stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap})
    pullOp (stationCopyBattery lab L a s) Q = Q := by
  classical
  intro lab R Q
  let W := stationCopyBattery lab L a s
  let basis := stationEquipmentBasis ι Key Group Slot
  let allowed : Set (StationNumberTag ι Key) := {b | (∑ j ∈ I, b.1 j) ≤ cap}
  have hField : Total (fun v : x.H.E => v) := by rw [totalSpan]; simp
  apply onTotal (pair_total_of_total lab.split hField (basisTotal basis))
  rintro ⟨v, p⟩
  let z := lab.split.pair v (basis p)
  have hColumn : Q z = if p.1 ∈ allowed then z else 0 := by
    change lab.split.right.pull (stationColumnProjection R allowed)
      (lab.split.pair v (stationEquipmentBasis ι Key Group Slot (p.1, p.2))) = _
    rw [← stationEquipmentColumns_ket p.1 p.2, lab.split.second, stationColumnProjection_apply]
    split
    · exact congrArg (lab.split.pair v) (stationEquipmentColumns_ket p.1 p.2)
    · exact (pairWith (QG.Scalar.Records.swapLegs lab.split) v).map_zero
  have hWait : W z = cis (-(s-a)*stationEquipmentLevel D key p) • z :=
    StationBatteryExchange.equipmentWait (hL := hL) s a v p
  change W.symm (Q (W z)) = Q z
  apply W.symm_apply_eq.mpr
  rw [hWait, map_smul, hColumn]
  split_ifs
  · exact hWait.symm
  · rw [smul_zero, map_zero]

end QG.Scalar.Measurements.Stations
