import QG.Scalar.Measurements.Stations.Writing.PilotOrdinaryTotal
import QG.Scalar.Measurements.Stations.Writing.StationTrialChange
import QG.Scalar.Measurements.Stations.Readout.ReaderCollectSum
import QG.Scalar.Measurements.Stations.Readout.StationRawRecord
import QG.Scalar.Measurements.Stations.Recovery.StationRetained

/-! Normal channels for the full ordinary trial and its installed stock maps. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness
open QG.Scalar.Records (postChannel postChannel_pull swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- The adaptive pilot and record-dependent read together give a normal channel. -/
theorem stationOrdinaryChannel {G K Y Z : Hilbert} (R : Split x.H K Y)
    (T : PilotPlan w P N L C) (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r) (W : Unitary Y Y) (D : ↥T.records → Unitary Y Y)
    (V : Iso G K) (F : ↥T.records → Channel K Z) :
    let A := fun r : ↥T.records => stationOrdinaryTrial R T U r.val (D r) W
    ∃ Φ : Channel G Z, ∀ X : Op Z, ∀ u v : G.E,
      ⟪u,Φ.pull X v⟫_ℂ = ∑ r : ↥T.records, ⟪V u, stationVacuum x R
        (sandwich (A r) (R.right.pull ((F r).pull X))) (V v)⟫_ℂ := by
  intro A
  have hMass (v : Y.E) : ∑ r, ‖A r v‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [A, stationOrdinaryTrial, mul_apply_eq_comp, unitaryOp, stationPilotAtoms,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map] using pilotOrdinaryTotal T U he R (W v)
  have hComplete : ∑ r, (A r).adjoint * A r = 1 := by
    apply operatorDiag
    intro v
    simpa only [sum_apply, inner_sum, mul_apply_eq_comp, one_apply_eq_self,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_sum] using
      congrArg Complex.ofReal (hMass v)
  let branch (r : ↥T.records) := postChannel R.right (F r)
  let trial := collectBranchChannel A branch hComplete
  let vacuum := stationStockInsert (swapLegs R) x.o (Cutoffs.vacuumNorm x.D)
  let enter := vacuum.comp V
  refine ⟨process trial enter, fun X u v => ?_⟩
  change ⟪u, sandwich enter.toContinuousLinearMap (trial.pull X) v⟫_ℂ = _
  rw [sandwichEntry]
  simp only [trial, collectBranchChannel_pull, branch, postChannel_pull, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (sandwichEntry vacuum.toContinuousLinearMap
    (sandwich (A r) (R.right.pull ((F r).pull X))) (V u) (V v)).symm

section Stock

variable {S : History → Tangent} {k : Scale N} {C₅ : Encoder}
    {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}
    {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert}

/-- The encoded input and the waited record read both factor through the original stock split. -/
theorem StationSharpRows.stockMaps (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) (s t : ℝ) :
    let Installed := B.calibrated sh sectors basis hx
    let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-s))
    ∃ (V : Iso k.Message B.stock) (F : ↥T.records → Channel B.stock Installed.output),
      (∀ a y, B.U.pair (V a) y = B.encoded a y) ∧
      (∀ r X, (F r).pull X = B.X.right.pull (pullOp u (Installed.blockRead X r))) := by
  intro Installed u
  let b := stationEquipmentBasis A.layout.Ports A.layout.Keys (StationRows.Group k A.layout.rows)
    (StationReaderSlot T.records)
  let reader := b ((0, fun _ => true), B.reader.nominal)
  have hReader : ‖reader‖ = 1 := b.orthonormal.norm_eq_one _
  let V := (stationStockInsert B.X reader hReader).comp (stationEncodedIsometry B.writer E)
  let record (r : ↥T.records) := inclusionChannel (readerRecordInsert Installed.record r)
  let F (r : ↥T.records) := postChannel B.X.right (postChannel (Witness.rotation u) (record r))
  have hRead (r : ↥T.records) (X : Op Installed.output) : (record r).pull X = Installed.blockRead X r := by
    change (inclusionChannel (readerRecordInsert Installed.record r)).pull X = _
    rw [station_inclusion_pull]
    change readerBlockRead Installed.record X r = _
    apply operatorDiag
    intro a
    rw [readerBlockSpec, Installed.blockSpec]
  refine ⟨V, F, fun _ _ => rfl, fun r X => ?_⟩
  simp only [F, postChannel_pull, rotationPull]
  exact congrArg (fun O : Op B.readLab.equipment => B.X.right.pull (pullOp u O)) (hRead r X)

end Stock

end QG.Scalar.Measurements.Stations
