import QG.Scalar.Measurements.Stations.Pulses.StationPulseWaitCut
import QG.Scalar.Measurements.Stations.Writing.StationProgramWait
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns

/-! Battery wait on the number columns and their bounded quadratures. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags

open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private StationBatteryExchange.equipmentWait from QG.Scalar.Measurements.Stations.Writing.StationProgramWait

set_option autoImplicit false

/-- Moving one number coordinate preserves the equipment energy. -/
theorem stationCountWait_numberMove {ι Key Group Slot : Type} [Fintype ι] [Fintype Key]
    [Fintype Group] [Fintype Slot] {c : Constants} (x : Realized c)
    (D : StationBatteryData Group Slot) (key : Group → Key) {L : ℝ} (hL : 0 < L)
    (a t : ℝ) (i : ι) (n m : ℕ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    Commute (unitaryOp (stationCopyBattery lab L a t))
      (lab.split.right.pull (stationNumberMove R i n m)) := by
  intro lab R
  let W := stationCopyBattery lab L a t
  let B := lab.split.right.pull (stationNumberMove R i n m)
  let basis := stationEquipmentBasis ι Key Group Slot
  have hField : Total (fun v : x.H.E => v) := by rw [totalSpan]; simp
  apply onTotal (pair_total_of_total lab.split hField (QG.Spectral.basisTotal basis))
  rintro ⟨v,p⟩
  let q : StationBatteryTag ι Key Group Slot := ((changeNumber p.1.1 i m,p.1.2),p.2)
  let z := lab.split.pair v (basis p)
  let z' := lab.split.pair v (basis q)
  let phase := cis (-(t-a)*stationEquipmentLevel D key p)
  have hMove : B z = if p.1.1 i = n then z' else 0 := by
    change lab.split.right.pull (stationNumberMove R i n m)
      (lab.split.pair v (stationEquipmentBasis ι Key Group Slot (p.1,p.2))) = _
    rw [← stationEquipmentColumns_ket p.1 p.2, lab.split.second, stationNumberMove_apply]
    split_ifs
    · exact congrArg (lab.split.pair v) (stationEquipmentColumns_ket q.1 q.2)
    · exact (pairWith (QG.Scalar.Records.swapLegs lab.split) v).map_zero
  have hWait : W z = phase • z :=
    StationBatteryExchange.equipmentWait (hL := hL) t a v p
  have hLevel : stationEquipmentLevel D key q = stationEquipmentLevel D key p := rfl
  have hWait' : W z' = phase • z' := by
    change W z' = cis (-(t-a)*stationEquipmentLevel D key p) • z'
    rw [← hLevel]
    exact StationBatteryExchange.equipmentWait (hL := hL) t a v q
  change W (B z) = B (W z)
  rw [hWait, map_smul, hMove]
  split_ifs
  · exact hWait'
  · rw [map_zero, smul_zero]

/-- The physical battery wait commutes with the quadratures and their input cuts. -/
theorem stationCountWait {ι Key Group Slot : Type} [Fintype ι] [Fintype Key]
    [Fintype Group] [Fintype Slot] {c : Constants} (x : Realized c)
    (D : StationBatteryData Group Slot) (key : Group → Key) {L : ℝ} (hL : 0 < L)
    (a t : ℝ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    (∀ m j, Commute (unitaryOp (stationCopyBattery lab L a t))
      (lab.split.right.pull (stationBoundedQuadrature R m j))) ∧
    (∀ m i, Commute (unitaryOp (stationCopyBattery lab L a t))
      (lab.split.right.pull (stationColumnProjection R {b | b.1 i ≤ m}))) := by
  intro lab R
  let W := unitaryOp (stationCopyBattery lab L a t)
  let pull := lab.split.right.pull
  have hSmul {B : Op lab.H} (h : Commute W B) (r : ℂ) : Commute W (r • B) := by
    show W * (r • B) = (r • B) * W
    rw [mul_smul_comm, smul_mul_assoc, h.eq]
  have hMove (r : ℝ) (i : ι) (n m : ℕ) :
      Commute W (pull (r • stationNumberMove R i n m)) := by
    change Commute W (pull ((r:ℂ) • stationNumberMove R i n m))
    rw [map_smul]
    exact hSmul (stationCountWait_numberMove x D key hL a t i n m) _
  constructor
  · intro m j
    change Commute W (pull (stationBoundedQuadrature R m j))
    rw [stationBoundedQuadrature, map_sum]
    apply Commute.sum_right
    intro n _
    have hUp := hMove (Real.sqrt ((n:ℝ)+1)) j.1 n (n+1)
    have hDown := hMove (Real.sqrt (n:ℝ)) j.1 n (n-1)
    split
    · rw [map_smul, map_sub]
      exact hSmul (hUp.sub_right hDown) Complex.I
    · rw [map_add]
      exact hUp.add_right hDown
  · intro m i
    let A := pull (stationColumnProjection R {b | b.1 i ≤ m})
    have hCut : pullOp (stationCopyBattery lab L a t) A = A := by
      simpa only [Finset.sum_singleton] using stationPulseWaitCut x D key hL {i} m a t
    apply ContinuousLinearMap.ext
    intro v
    exact ((stationCopyBattery lab L a t).symm_apply_eq.mp (DFunLike.congr_fun hCut v)).symm

end QG.Scalar.Measurements.Stations
