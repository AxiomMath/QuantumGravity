import QG.Scalar.Measurements.Stations.Readout.StationNumberBlock
import QG.Scalar.Measurements.Stations.Readout.StationPassiveBand

/-! Number blocks under multiplicative pullbacks and the receiver factorization. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Spectral (basisTotal)
open QG.Scalar.Records (ket_total swapLegs)
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false

theorem stationNumberBlock_map {ρ : Type} [Fintype ρ] {H K : Hilbert}
    (D : ρ → ℕ → ℕ → Op H) (p q : ρ → ℕ) (L : Op H → Op K)
    (hOne : L 1 = 1) (hMul : ∀ X Y, L (X*Y) = L X * L Y) :
    stationNumberBlock (fun i n m => L (D i n m)) p q = L (stationNumberBlock D p q) := by
  unfold stationNumberBlock
  induction (Finset.univ : Finset ρ).toList with
  | nil => simpa only [List.map_nil, List.prod_nil] using hOne.symm
  | cons i l ih => simp only [List.map_cons, List.prod_cons, hMul, ih]

theorem stationNumberBlock_passive {ρ : Type} [Fintype ρ] {N : ℕ} {k : Scale N}
    {A : Layout k} {Q : Mask} {H : Hilbert} (T : Columns H (RegisterIndex A))
    (U : Unitary H H) (hu : PassiveUndo A T Q U) (i : Fin k.s)
    (e : ρ → A.Ports) (he : ∀ j, (e j).2.1 = i) (p q : ρ → ℕ) (C : Op H)
    (hc : ∀ j : A.Ports, j.2.1 = i → ∀ n m, Commute C (stationNumberMove T j n m)) :
    Commute C (pullOp U (stationNumberBlock (fun j => stationNumberMove T (e j)) p q)) := by
  have hMul (X Y : Op H) : pullOp U (X * Y) = pullOp U X * pullOp U Y := by
    apply ContinuousLinearMap.ext
    intro v
    change U.symm (X (Y (U v))) = U.symm (X (U (U.symm (Y (U v)))))
    rw [U.apply_symm_apply]
  rw [← stationNumberBlock_map _ p q (pullOp U) (unitPull U) hMul]
  unfold stationNumberBlock
  apply Commute.list_prod_right
  intro X hX
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hX
  exact stationPassiveBand T U hu (e j) C (fun t ht => hc t (ht.trans (he j))) (p j) (q j)

theorem SurvivorReceiverFactors.pull {N : ℕ} {k : Scale N} {A : Layout k} {Q : Mask}
    {B H : Hilbert} {I : Type} [Fintype I]
    {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
    (F : SurvivorReceiverFactors A Q ports record) (D : Op (SurvivorNumber k Q)) :
    F.input.left.pull D = record.right.pull (F.equipment.split.left.pull D) := by
  let e := survivorReceiverIndex A Q
  have hPair (x : (SurvivorNumber k Q).E) (s : SurvivorReceiverRest A Q) (u : ports.rem.E) (r : I) :
      F.input.pair x (F.records.pair (F.equipment.restSplit.pair (stationCountBasis _ s) u) (ket r)) =
        record.pair (ket r) (F.equipment.split.pair x (F.equipment.restSplit.pair (stationCountBasis _ s) u)) := by
    let b := F.equipment.restSplit.pair (stationCountBasis _ s) u
    let P := pairWith F.input (F.records.pair b (ket r))
    let R := (pairWith (swapLegs record) (ket r)).comp (pairWith F.equipment.split b)
    have hEq : P = R := by
      apply onTotal (basisTotal (stationCountBasis (SurvivorPorts k Q → ℕ)))
      intro n
      let j := e.symm (n,s)
      have hj : e j = (n,s) := e.apply_symm_apply _
      have hColumn := (F.column j.1 j.2 u r).trans
        (congrArg (record.pair (ket r)) (F.equipment.column j u).symm)
      change F.input.pair (stationCountBasis _ (e j).1)
          (F.records.pair (F.equipment.restSplit.pair (stationCountBasis _ (e j).2) u) (ket r)) =
        record.pair (ket r) (F.equipment.split.pair (stationCountBasis _ (e j).1)
          (F.equipment.restSplit.pair (stationCountBasis _ (e j).2) u)) at hColumn
      rw [hj] at hColumn
      exact hColumn
    exact DFunLike.congr_fun hEq x
  apply onTotal (pair_total_of_total record (ket_total I) (stationColumns_total ports))
  rintro ⟨r,⟨⟨a,z⟩,u⟩⟩
  change F.input.left.pull D (record.pair (ket r) (ports.V (a,z) u)) =
    record.right.pull (F.equipment.split.left.pull D) (record.pair (ket r) (ports.V (a,z) u))
  conv_lhs => rw [← F.column a z u r, F.input.first]
  conv_rhs => rw [record.second, ← F.equipment.column (a,z) u, F.equipment.split.first]
  exact hPair _ _ u r

end QG.Scalar.Measurements.Stations
