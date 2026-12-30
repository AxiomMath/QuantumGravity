import QG.Scalar.Measurements.Stations.Recovery.StationWorkspace
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression
import QG.Scalar.BlackHoles.Records.Memory.Flagged

/-! The actual local read on the chronological memory leg, with the full
remainder and failure flag retained. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Canonical
open QG.Canonical.StationRows QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression (extract extract_action)
open private stationUndoIso stationUndoOp from QG.Scalar.Measurements.Stations.Recovery.StationWorkspace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {N : ℕ} {k : Scale N} {A : Layout k} {C₅ : Encoder} {E : Code k C₅}
  {B H G J : Hilbert} {I : Type} [Fintype I]
  {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
  {Q : Mask} {access kept : Algebra H}

private def stationLocalReadChannel (D : LocalRead A E ports record Q access kept) :
    Channel H D.checked.output :=
  postChannel (inclusionChannel (stationUndoIso record D.undo))
    (postChannel (inclusionChannel D.checked.read) (inclusionChannel D.checked.correction))

private theorem stationLocalReadChannel_pull (D : LocalRead A E ports record Q access kept)
    (X : Op D.checked.output) :
    (stationLocalReadChannel D).pull X = D.run A X := by
  simp only [stationLocalReadChannel, postChannel_pull, station_inclusion_pull,
    LocalRead.run, Checked.run, Function.comp_apply, stationUndoOp]
  rfl

/-- The local read extends to the actual chronological split. Its message
and failure flag have the prescribed pullbacks on that same split. -/
theorem stationDecodedTrial_exists (D : LocalRead A E ports record Q access kept)
    (raw : Split H G J) :
    ∃ (F J' : Hilbert) (output : Split D.checked.output G J')
      (env : Split D.checked.waste G F) (finished : Split k.Message F J') (U : Channel J J')
      (decoder : Channel J k.Message),
      ProductAction raw output (D.run A) (identityOp G) U.pull ∧
      (∀ X Y Z, finished.left.pull X * finished.right.pull (env.left.pull Y * env.right.pull Z) =
        output.left.pull (D.checked.split.left.pull X * D.checked.split.right.pull Y) *
          output.right.pull Z) ∧
      (∀ X, decoder.pull X = raw.left.pull (D.run A (D.checked.split.left.pull X))) ∧
      (∀ X, U.pull (finished.left.pull X) = decoder.pull X) ∧
      Accessible (liftAlgebra raw access) decoder.pull ∧
      IsStarProjection (output.left.pull (D.checked.split.right.pull D.checked.failure)) ∧
      U.pull (output.left.pull (D.checked.split.right.pull D.checked.failure)) =
        raw.left.pull (oneKraus (record.right.pull (unitaryOp D.undo)) D.checked.failed) := by
  obtain ⟨J', ⟨output⟩⟩ := hasSplit D.checked.output G
  obtain ⟨F, ⟨env⟩⟩ := hasSplit D.checked.waste G
  obtain ⟨finished, hRegroup⟩ := station_regroup D.checked.split output env
  let run := stationLocalReadChannel D
  let U := extract raw output run
  let decoder := postChannel raw.left (postChannel run D.checked.split.left)
  have hAction : ProductAction raw output (D.run A) (identityOp G) U.pull := by
    rw [show D.run A = run.pull from funext (stationLocalReadChannel_pull D) |>.symm]
    exact extract_action raw output run
  have hLift (T : Op D.checked.output) :
      U.pull (output.left.pull T) = raw.left.pull (D.run A T) := by
    simpa only [output.right.total, identityOp, id_eq, raw.right.total, mul_one] using
      hAction.2.2.2 T 1
  have hMessage (X : Op k.Message) :
      decoder.pull X = raw.left.pull (D.run A (D.checked.split.left.pull X)) := by
    simp only [decoder, postChannel_pull, run, stationLocalReadChannel_pull]
  refine ⟨F, J', output, env, finished, U, decoder, hAction, hRegroup, hMessage, ?_, ?_, ?_, ?_⟩
  · intro X
    have h := hRegroup X 1 1
    simp only [Channel.total, mul_one] at h
    rw [h, hLift, hMessage]
  · intro X
    rw [hMessage]
    have hX := D.messageAccess X
    exact fun T hT => (hT _ (Or.inl ⟨_, hX, rfl⟩)).symm
  · exact split_left_projection output (split_left_projection (swapLegs D.checked.split)
      (split_left_projection D.checked.retained
        ⟨D.checked.flagProjection.2, D.checked.flagProjection.1⟩))
  · rw [hLift]
    rfl

end QG.Scalar.Measurements.Stations
