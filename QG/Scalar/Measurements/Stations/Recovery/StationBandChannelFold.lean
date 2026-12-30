import QG.Scalar.Measurements.Stations.Writing.StationCopySlice
import QG.Scalar.Measurements.Stations.Recovery.StationRetained
import QG.Scalar.Measurements.Stations.Recovery.StationInnerStock
import QG.Scalar.Measurements.Stations.Recovery.StationBandDecoder

/-! Channel realization of the fixed-record fold on the logical register. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (postChannel postChannel_pull swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

/-- Vacuum resets between the bands realize a normal channel for any
fixed input isometry and readout. -/
theorem vacuumFold {G K : Hilbert} (input : Iso G B.rest) (read : Channel B.rest K)
    (U V : Fin k.s → Unitary Y Y) :
    ∃ Φ : Channel G K, ∀ X z t, ⟪z,Φ.pull X t⟫_ℂ =
      ⟪input z, ((Finset.univ : Finset (Fin k.s)).toList.foldl
        (fun F j => stationVacuum x B.R
          (sandwich (unitaryOp (V j) * unitaryOp (U j)) (B.R.right.pull F)))
        (read.pull X)) (input t)⟫_ℂ := by
  let vacant : Iso B.rest Y :=
    { toLinearMap := (pairWith (swapLegs B.R) x.o).toLinearMap
      norm_map' := fun t => by
        change ‖B.R.pair x.o t‖ = ‖t‖
        rw [pairNorm, Cutoffs.vacuumNorm x.D, one_mul] }
  let gate (j : Fin k.s) :=
    (V j).toLinearIsometry.comp ((U j).toLinearIsometry.comp vacant)
  let step (j : Fin k.s) : Channel B.rest B.rest :=
    postChannel (inclusionChannel (gate j)) B.R.right
  let transform (F : Op B.rest) (j : Fin k.s) :=
    stationVacuum x B.R (sandwich (unitaryOp (V j) * unitaryOp (U j)) (B.R.right.pull F))
  have hStep (j : Fin k.s) (F : Op B.rest) : (step j).pull F = transform F j := by
    rw [show (step j).pull F = isometry (gate j) (B.R.right.pull F) from
      station_inclusion_pull (gate j) (B.R.right.pull F)]
    apply operatorDiag
    intro t
    change ⟪t, sandwich (gate j).toContinuousLinearMap (B.R.right.pull F) t⟫_ℂ =
      ⟪t, sandwich (pairWith (swapLegs B.R) x.o)
        (sandwich (unitaryOp (V j) * unitaryOp (U j)) (B.R.right.pull F)) t⟫_ℂ
    rw [sandwichEntry, sandwichEntry, sandwichEntry]
    simp only [mul_apply_eq_comp]
    rfl
  let extend (D₀ : Channel B.rest K) (j : Fin k.s) :=
    postChannel (step j) D₀
  have hFold (l : List (Fin k.s)) (D₀ : Channel B.rest K)
      (X : Op K) :
      (l.foldl extend D₀).pull X = l.foldl transform (D₀.pull X) := by
    induction l generalizing D₀ with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldl_cons, List.foldl_cons, ih]
      rw [show (extend D₀ j).pull X = transform (D₀.pull X) j from hStep j (D₀.pull X)]
  let order := (Finset.univ : Finset (Fin k.s)).toList
  refine ⟨postChannel (inclusionChannel input) (order.foldl extend read), fun X z t => ?_⟩
  rw [postChannel_pull, station_inclusion_pull, hFold]
  change ⟪z, sandwich input.toContinuousLinearMap
      (order.foldl transform (read.pull X)) t⟫_ℂ = _
  rw [sandwichEntry]
  rfl

/-- The inner code and the reader vacuum on the joint stock, before the idle. -/
def logicalStock : Iso (StationRows.Logical k) B.stock :=
  let v := stationEquipmentBasis A.layout.Ports A.layout.Keys
    (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)
  (stationStockInsert B.X (v ((0,fun _ => true),B.reader.nominal))
    (v.orthonormal.norm_eq_one _)).comp B.innerStock

/-- The same logical stock on the chosen idle column. -/
def logicalInput (y : B.idle.E) (hy : ‖y‖ = 1) : Iso (StationRows.Logical k) B.rest :=
  (stationStockInsert B.U y hy).comp B.logicalStock

/-- The vacuum insertions, band unitaries and decoder define a logical channel. -/
theorem bandChannelFold (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (y : B.idle.E) (hy : ‖y‖ = 1) {M Q : Mask}
    {d : ReadDecoder (B.calibrated sh sectors basis hx) E M Q} (R : StationBandDecoder d)
    (U V : Fin k.s → Unitary Y Y) :
    ∃ Ψ : Channel (StationRows.Logical k) (StationRows.Logical k),
      ∀ (X : Op (StationRows.Logical k)) (z t : (StationRows.Logical k).E),
        ⟪z, Ψ.pull X t⟫_ℂ =
          ⟪B.innerInput y z, ((Finset.univ : Finset (Fin k.s)).toList.foldl
            (fun F j => stationVacuum x B.R
              (sandwich (unitaryOp (V j) * unitaryOp (U j)) (B.R.right.pull F)))
            (B.U.left.pull (B.X.right.pull (R.test X)))) (B.innerInput y t)⟫_ℂ := by
  let input := B.logicalInput y hy
  let read : Channel B.rest (StationRows.Logical k) :=
    postChannel B.U.left (postChannel B.X.right
      (postChannel (Witness.rotation d.undo)
        (postChannel R.factor.equipment.split.left R.read.split.left)))
  have hRead (X : Op (StationRows.Logical k)) :
      read.pull X = B.U.left.pull (B.X.right.pull (R.test X)) := by
    simp only [read, postChannel_pull, rotationPull, StationBandDecoder.test]
    rfl
  obtain ⟨Ψ,hΨ⟩ := B.vacuumFold input read U V
  refine ⟨Ψ, fun X z t => ?_⟩
  rw [hΨ, hRead]
  rfl

end StationSharpRows

end QG.Scalar.Measurements.Stations
