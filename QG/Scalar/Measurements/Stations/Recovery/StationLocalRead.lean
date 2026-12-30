import QG.Scalar.Measurements.Stations.Readout.StationPassiveUndo
import QG.Scalar.Measurements.Stations.Recovery.StationChecked

/-! Chronological local reads for every collected triple. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {N : ℕ} {k : Scale N} {C₅ : Encoder}
  {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C}

theorem receiverLocalRead_exists (D : Reader w S A T) (E : Code k C₅) (hC : FiveCode C₅)
    (M Q : Mask) (hQ : Q.card = 3) (U : Unitary D.lab.equipment D.lab.equipment)
    (hPassive : PassiveUndo A.layout D.ports Q U)
    (hUndo : D.record.right.pull (unitaryOp U) ∈ memoryAlgebra D Q)
    (hFlags : ∀ j X, Flag A.layout D.ports j X →
      Commute (D.record.right.pull X) (D.record.right.pull (unitaryOp U))) :
    Nonempty (ReadDecoder D E M Q) := by
  obtain ⟨F,hF⟩ := survivorReceiverFactors_left_exists A.layout Q D.ports D.record
  obtain ⟨R⟩ := survivorRead_exists C₅ hC k Q hQ
  obtain ⟨V⟩ := survivorLift_exists R F.input
  let K := stationChecked E V.logical V.read
  have hAccess := receiverOccupation_access D F hF
  have hInner : Accessible (memoryAlgebra D Q) K.inner.pull := by
    intro X
    change V.channel.pull X ∈ memoryAlgebra D Q
    rw [V.channel_pull]
    exact hAccess _
  have hConj (X : Op D.output) (hX : X ∈ memoryAlgebra D Q) :
      oneKraus (D.record.right.pull (unitaryOp U)) X ∈ memoryAlgebra D Q := by
    unfold memoryAlgebra at hUndo hX ⊢
    exact receiverGenerated_conjugate hUndo hX
  have hKept (X : Op D.output) (hX : X ∈ preservedIndicators D M Q) :
      (∀ Y, Commute X (F.input.left.pull Y)) ∧
      Commute X (D.record.right.pull (unitaryOp U)) := by
    rcases hX with hX | (⟨r,rfl⟩ | (hX | ⟨Y,⟨j,hY⟩,rfl⟩))
    · exact ⟨fun Y => hX _ (hAccess Y), hX _ hUndo⟩
    · refine ⟨fun Y => ?_, split_commute D.record _ _⟩
      rw [hF]
      exact split_commute D.record _ _
    · rw [Set.mem_singleton_iff.mp hX, Reader.vetoFlag]
      refine ⟨fun Y => ?_, split_commute D.record _ _⟩
      rw [hF]
      exact split_commute D.record _ _
    · refine ⟨fun Z => ?_, hFlags j Y hY⟩
      rw [hF]
      exact receiverSplit_right_commute D.record
        (receiverOccupation_flag_commute A.layout Q F.equipment Z j Y hY)
  refine ⟨{
    undo := U
    passive := hPassive
    checked := K
    innerAligned := F.aligned hQ V
    memory := V.receiverMemory
    preserves := ?_
    messageAccess := ?_
    failureAccess := ?_
  }⟩
  · intro X hX
    obtain ⟨hKeep,hComm⟩ := hKept X hX
    change oneKraus (D.record.right.pull (unitaryOp U))
      (isometry V.read (V.logical.right.pull (V.receiverMemory.pull X))) = X
    rw [V.receiverMemory_recovers X hKeep]
    exact receiverUndo_preserves D.record U X hComm
  · intro X
    change oneKraus (D.record.right.pull (unitaryOp U)) (K.message X) ∈ memoryAlgebra D Q
    rw [K.message_eq]
    exact hConj _ (hInner _)
  · rw [K.failed_eq]
    exact hConj _ (hInner _)

/-- One family from the actual installed columns. The input mask need
only contain the pilot disk. The surviving triple may omit it. -/
def receiverTripleDecoders (D : Reader w S A T) (E : Code k C₅) (hC : FiveCode C₅) :
    TripleDecoders D E := by
  intro M Q _ _ hQ
  apply Classical.choice
  obtain ⟨U,hPass,hMem,hFlags⟩ := stationPassiveUndo_exists D Q
  exact receiverLocalRead_exists D E hC M Q hQ U hPass hMem hFlags

end QG.Scalar.Measurements.Stations
