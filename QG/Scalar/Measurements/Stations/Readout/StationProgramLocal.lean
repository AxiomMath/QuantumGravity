import QG.Scalar.Measurements.Stations.Writing.StationCountWait
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixTransport
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart

/-! Programmed exchanges preserve the number algebra outside their active modes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 3072

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral QG.Canonical.StationFlags
open scoped Classical

open private forward_zero from QG.Oscillator.Dynamics
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationMask_change_outside from QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixTransport
open private stationPull_commute from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationEquipmentCommute_iff stationEquipmentEntry_commute
  from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
  {c : Constants} {x : Realized c} {D : StationBatteryData Group Slot}
  {key : Group → Key} {L : ℝ} {hL : 0 < L}
  {w : Field x} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}

/-- A number move outside the exchange modes commutes with the waited program. -/
theorem StationBatteryExchange.program_numberMove
    (X : StationBatteryExchange x D key hL T I i cap) (out : Slot) (u s : ℝ)
    (j : ι) (hj : j ∉ I) (n m : ℕ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    Commute (pullOp (stationCopyBattery lab L u s) (X.program out))
      (lab.split.right.pull (stationNumberMove R j n m)) := by
  intro lab R
  let move := lab.split.right.pull (stationNumberMove R j n m)
  let basis := stationEquipmentBasis ι Key Group Slot
  let next (p : StationBatteryTag ι Key Group Slot) : StationBatteryTag ι Key Group Slot :=
    ((changeNumber p.1.1 j m, p.1.2), p.2)
  let programTag := stationProgramTag I key i (D.nominal i) out
  have hZeroWaitOp : unitaryOp (stationCopyBattery lab L u u) = 1 := by
    have hZero : unitaryOp (Oscillator.waitUnitary c.hbar lab.A (L*(u-u))) = 1 := by
      apply ContinuousLinearMap.ext
      intro z
      change Oscillator.waitUnitary c.hbar lab.A (L*(u-u)) z = z
      rw [sub_self, mul_zero, Oscillator.waitUnitary_apply, forward_zero, boundedOne]
    rw [stationCopyBattery_op, hZero, lab.split.right.total]
  have hZeroWait (z : lab.H.E) : stationCopyBattery lab L u u z = z :=
    DFunLike.congr_fun hZeroWaitOp z
  have hProgramBasis (a : ι → ℕ) (v : T.rem.E) (p : StationBatteryTag ι Key Group Slot) :
      X.program out (lab.split.pair (T.V a v) (basis p)) =
        if (∑ l ∈ I, a l) ≤ cap ∧ (∑ l ∈ I, p.1.1 l) ≤ cap then
          lab.split.pair (T.V (maskReplace a p.1.1 I) v) (basis (programTag a p)) else 0 := by
    have h := X.programWait_basis out u u a v p
    change (stationCopyBattery lab L u u).symm
      (X.program out (stationCopyBattery lab L u u (lab.split.pair (T.V a v) (basis p)))) = _ at h
    rw [hZeroWait] at h
    have h := (stationCopyBattery lab L u u).symm_apply_eq.mp h
    rw [hZeroWait] at h
    simpa [cis, programTag, basis] using h
  have hMove (v : x.H.E) (p : StationBatteryTag ι Key Group Slot) :
      move (lab.split.pair v (basis p)) =
        if p.1.1 j = n then lab.split.pair v (basis (next p)) else 0 := by
    change lab.split.right.pull (stationNumberMove R j n m)
      (lab.split.pair v (stationEquipmentBasis ι Key Group Slot (p.1,p.2))) = _
    rw [← stationEquipmentColumns_ket p.1 p.2, lab.split.second, stationNumberMove_apply]
    split_ifs
    · exact congrArg (lab.split.pair v) (stationEquipmentColumns_ket (next p).1 (next p).2)
    · exact (pairWith (Records.swapLegs lab.split) v).map_zero
  have hProgramCommute : Commute (X.program out) move := by
    apply onTotal (pair_total_of_total lab.split (stationColumns_total T.toColumns) (basisTotal basis))
    rintro ⟨⟨a,v⟩,p⟩
    have hCut : (∑ l ∈ I, (next p).1.1 l) = ∑ l ∈ I, p.1.1 l :=
      Finset.sum_congr rfl fun l hl => by
        have hlj : l ≠ j := fun h => hj (h ▸ hl)
        simp [next, changeNumber, Function.update_of_ne hlj]
    have hMask := stationMask_change_outside hj a p.1.1 m
    have hTag : programTag a (next p) = next (programTag a p) :=
      congrArg (fun b => ((b, (programTag a p).1.2), (programTag a p).2)) hMask.2
    have hNumber : (programTag a p).1.1 j = p.1.1 j := by
      simp [programTag, stationProgramTag, stationExchangeTag, maskReplace, hj]
    change X.program out (move (lab.split.pair (T.V a v) (basis p))) =
      move (X.program out (lab.split.pair (T.V a v) (basis p)))
    rw [hMove, hProgramBasis]
    by_cases hEnabled : (∑ l ∈ I, a l) ≤ cap ∧ (∑ l ∈ I, p.1.1 l) ≤ cap
    · rw [ite_eq_left hEnabled, hMove, hNumber]
      split_ifs
      · rw [hProgramBasis, hCut, ite_eq_left hEnabled, hMask.1, hTag]
      · rw [map_zero]
    · rw [ite_eq_right hEnabled, map_zero]
      split_ifs
      · rw [hProgramBasis, hCut, ite_eq_right hEnabled]
      · rw [map_zero]
  let wait := stationCopyBattery lab L u s
  have hWaitCommute : Commute (unitaryOp wait) move :=
    stationCountWait_numberMove x D key hL u s j n m
  have hMoveFixed : pullOp wait move = move := by
    apply ContinuousLinearMap.ext
    intro v
    change wait.symm (move (wait v)) = move v
    exact wait.symm_apply_eq.mpr (DFunLike.congr_fun hWaitCommute.eq v).symm
  simpa only [hMoveFixed] using stationPull_commute wait hProgramCommute

/-- The program commutes with tests in the double commutant of the unused number moves. -/
theorem StationBatteryExchange.program_local
    (X : StationBatteryExchange x D key hL T I i cap) (out : Slot) (u s : ℝ)
    (J : Finset ι) (hJ : Disjoint I J) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    ∀ B : Op lab.equipment,
    (∀ C : Op lab.equipment, (∀ j ∈ J, ∀ n m, Commute C (stationNumberMove R j n m)) → Commute C B) →
    Commute (pullOp (stationCopyBattery lab L u s) (X.program out)) (lab.split.right.pull B) := by
  intro lab R B hB
  have hTotal : Total (fun v : x.H.E => v) := (totalSpan _).mpr (by simp)
  apply (stationEquipmentCommute_iff lab.split hTotal _ B).mpr
  intro v z
  apply hB
  intro j hj n m
  exact stationEquipmentEntry_commute lab.split
    (X.program_numberMove out u s j (fun h => (Finset.disjoint_left.mp hJ h) hj) n m) v z

end QG.Scalar.Measurements.Stations
