import QG.Scalar.Measurements.Stations.Readout.ReaderCollectSum
import QG.Scalar.Measurements.Survey.Estimation.PilotTotal
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Witness.Global

/-! Literal terminal collection for the reader on its stored-record register
and the entire equipment. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness
open QG.Scalar.Records (swapLegs postChannel postChannel_pull)
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

variable {K O : Hilbert} {ι : Type} [Fintype ι]

/-- Insert the record ket on the left without changing the equipment vector. -/
def readerRecordInsert (record : Split (Register ι) K O) (r : ι) : Iso K O where
  toLinearMap := (pairWith (swapLegs record) (ket r)).toLinearMap
  norm_map' u := by
    change ‖record.pair (ket r) u‖ = ‖u‖
    rw [pairNorm, show ‖ket r‖ = 1 from (EuclideanSpace.basisFun ι ℂ).norm_eq_one r, one_mul]

/-- Compression to one actual output record block. -/
def readerBlockRead (record : Split (Register ι) K O) (B : Op O) (r : ι) : Op K :=
  sandwich (readerRecordInsert record r).toContinuousLinearMap B

theorem readerBlockSpec (record : Split (Register ι) K O) (B : Op O) (r : ι) (u v : K.E) :
    ⟪u, readerBlockRead record B r v⟫_ℂ =
      ⟪record.pair (ket r) u, B (record.pair (ket r) v)⟫_ℂ :=
  sandwichEntry (readerRecordInsert record r).toContinuousLinearMap B u v

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ}

private def terminalBranch (lab : Apparatus x) (initial : Channel x.H lab.H)
    (U : Unitary lab.H lab.H) (record : Split (Register ι) lab.equipment O) (r : ι) :
    Channel x.H O :=
  postChannel initial
    (postChannel (rotation U)
      (postChannel lab.split.right (inclusionChannel (readerRecordInsert record r))))

private theorem terminalBranch_pull (lab : Apparatus x) (initial : Channel x.H lab.H)
    (U : Unitary lab.H lab.H) (record : Split (Register ι) lab.equipment O) (r : ι)
    (B : Op O) :
    (terminalBranch lab initial U record r).pull B =
      initial.pull (pullOp U (lab.split.right.pull (readerBlockRead record B r))) := by
  have h : (inclusionChannel (readerRecordInsert record r)).pull B = readerBlockRead record B r := by
    change (sandwich (readerRecordInsert record r).toContinuousLinearMap +
      sandwich (0 : Between lab.equipment O)) B = _
    rw [add_apply, sandwichZero, add_zero]
    rfl
  rw [terminalBranch, postChannel_pull, postChannel_pull, postChannel_pull, rotationPull, h]

/-- Choose the reader's output carrier and its record and collection fields
from the actual pilot outcomes, the fresh initialization and the terminal runs. -/
theorem exists_readerCollect (T : PilotPlan w P N L C) (lab : Apparatus x)
    (stock : State lab.equipment) (init : Pull x.H lab.H)
    (supply : Fresh lab.split stock init) (U : Mask → Record → ℝ → Unitary lab.H lab.H) :
    ∃ (output : Hilbert) (record : Split (Register (↥T.records)) lab.equipment output)
      (blockRead : Op output → (↥T.records) → Op lab.equipment),
      (∀ B r u v, ⟪u, blockRead B r v⟫_ℂ =
        ⟪record.pair (ket r) u, B (record.pair (ket r) v)⟫_ℂ) ∧
      ∃ collect : Mask → Channel x.H output, ∀ M B,
        (collect M).pull B = ∑ r : ↥T.records, oneKraus (T.outcome r.val)
          (init (pullOp (U M r.val (L * P.time)) (lab.split.right.pull (blockRead B r)))) := by
  obtain ⟨output, ⟨record⟩⟩ := hasSplit (Register (↥T.records)) lab.equipment
  obtain ⟨initial, hinitial⟩ := supply.1
  let A (r : ↥T.records) := T.outcome r.val
  let D (M : Mask) (r : ↥T.records) := terminalBranch lab initial (U M r.val (L * P.time)) record r
  have complete : (∑ r, (A r).adjoint * A r) = 1 := by
    exact (Finset.sum_coe_sort T.records (fun r => (T.outcome r).adjoint * T.outcome r)).trans (pilot_total T)
  refine ⟨output, record, readerBlockRead record, readerBlockSpec record,
    fun M => collectBranchChannel A (D M) complete, ?_⟩
  intro M B
  rw [collectBranchChannel_pull]
  apply Finset.sum_congr rfl
  intro r _
  simp only [A, D, terminalBranch_pull, ← hinitial]

end QG.Scalar.Measurements.Stations
