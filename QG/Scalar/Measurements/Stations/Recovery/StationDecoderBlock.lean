import QG.Scalar.Measurements.Stations.Recovery.StationSplitRead
import QG.Scalar.Measurements.Stations.Readout.StationPassiveUndo
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverMemory

/-! Logical, message and failure tests on every record of one installed decoder. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder}
  {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C}

private theorem stationDecoder_recordBlock (D : Reader w S A T)
    (U : Unitary D.lab.equipment D.lab.equipment) (B : Op D.lab.equipment) (r : ↥T.records) :
    D.blockRead (oneKraus (D.record.right.pull (unitaryOp U)) (D.record.right.pull B)) r =
      pullOp U B := by
  have hAdj : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  have hPull : oneKraus (D.record.right.pull (unitaryOp U)) (D.record.right.pull B) =
      D.record.right.pull (pullOp U B) := by
    change (D.record.right.pull (unitaryOp U)).adjoint *
      (D.record.right.pull B * D.record.right.pull (unitaryOp U)) = _
    rw [← pullAdjoint, hAdj, ← receiverSplit_right_mul, ← receiverSplit_right_mul, pullOp, mul_assoc]
  rw [hPull]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [D.blockSpec, D.record.second, D.record.inner, ket_inner, ite_eq_left rfl, one_mul]

theorem stationDecoderBlock (D : Reader w S A T) (E : Code k C₅) (M Q : Mask) (hQ : Q.card = 3)
    {R : Hilbert} (J : Split (Logical k) R (SurvivorNumber k Q))
    (hJ : ∀ (X : Op (Logical k)) i j m,
      ⟪survivorNumberCol C₅ Q i m, J.left.pull X (survivorNumberCol C₅ Q j m)⟫_ℂ =
        ⟪ket i, X (ket j)⟫_ℂ) :
    ∃ (F : SurvivorReceiverFactors A.layout Q D.ports D.record) (L : ReadDecoder D E M Q),
    let test := fun X => pullOp L.undo (F.equipment.split.left.pull (J.left.pull X))
    (∀ X r, D.blockRead (oneKraus (D.record.right.pull (unitaryOp L.undo))
      (L.checked.inner.pull X)) r = test X) ∧
    (∀ X r, D.blockRead (oneKraus (D.record.right.pull (unitaryOp L.undo))
      (L.checked.message X)) r = test (isometry L.checked.outer (L.checked.code.left.pull X))) ∧
    (∀ r, D.blockRead (oneKraus (D.record.right.pull (unitaryOp L.undo))
      L.checked.failed) r = test (1-L.checked.project)) := by
  obtain ⟨U, hPassive, hUndo, hFlags⟩ := stationPassiveUndo_exists D Q
  obtain ⟨F, L, _, hPull⟩ := stationSplitRead D E M Q hQ U hPassive hUndo hFlags J hJ
  have hLogical (X : Op (Logical k)) (r : ↥T.records) :
      D.blockRead (oneKraus (D.record.right.pull (unitaryOp L.undo)) (L.checked.inner.pull X)) r =
        pullOp L.undo (F.equipment.split.left.pull (J.left.pull X)) := by
    rw [hPull, stationDecoder_recordBlock]
  refine ⟨F, L, hLogical, ?_, ?_⟩
  · intro X r
    rw [L.checked.message_eq]
    exact hLogical _ r
  · intro r
    rw [L.checked.failed_eq]
    exact hLogical _ r

end QG.Scalar.Measurements.Stations
