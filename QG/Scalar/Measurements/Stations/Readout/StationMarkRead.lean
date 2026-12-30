import QG.Scalar.Measurements.Stations.Readout.StationMarkAccess
import QG.Scalar.Measurements.Stations.Recovery.StationJointFlag
import QG.Scalar.Measurements.Stations.Recovery.StationChecked
import QG.Canonical.Stations

/-! The marked joint message and complement flag use the same physical
inner read and the same outer correction. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Scalar.Records
open QG.Canonical.StationRows QG.Canonical.MarkRead

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
  {L : ℝ} {axis : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}
  {C₅ : Encoder}

theorem stationMarkRead_exists (F : Frame w k L axis patch) (P : Apparatus x)
    (E : Code k C₅) (hC : FiveCode C₅) (Q : Mask) (hQ : Q.card = 3) :
    Nonempty (QG.Canonical.MarkRead.Read F P E Q (stationMarkAccess P patch Q)) := by
  obtain ⟨G,D,V,hAligned⟩ := survivorMarkRead_exists F P C₅ hC Q hQ
  let C := stationChecked E V.logical V.read
  have hAccess : Accessible (stationMarkAccess P patch Q) C.inner.pull := G.inner_access V
  have hProjection : IsStarProjection C.flag := ⟨C.flagProjection.2, C.flagProjection.1⟩
  obtain ⟨J,hMarginal,hBranch⟩ := stationJointFlag_exists C.code C.flag hProjection
  let joint := postChannel C.inner (postChannel (inclusionChannel C.outer) J)
  let msg := postChannel joint (stationFlagSplit k.Data).left
  have hjoint (X : Op (Register (k.Data × Bit))) :
      joint.pull X = C.inner.pull (isometry C.outer (J.pull X)) := by
    simp only [joint, postChannel_pull, station_inclusion_pull]
  refine ⟨{
    checked := C
    innerAligned := hAligned
    innerAccess := hAccess
    finiteSplit := stationFlagSplit k.Data
    joint := joint
    jointAccess := fun X => by rw [hjoint]; exact hAccess _
    message := msg
    messageMarginal := fun _ => rfl
    sameMessage := fun X => ?_
    flagBranches := fun i X => ?_
  }⟩
  · change joint.pull ((stationFlagSplit k.Data).left.pull X) = C.message X
    rw [hjoint, hMarginal, C.message_eq]
  · let Y : Op C.syndrome := if i = 0 then 1 - C.flag else C.flag
    have hY : (if i = 0 then 1 - C.failure else C.failure) = C.retained.left.pull Y := by
      by_cases hi : i = 0 <;> simp [Y, hi, Checked.failure, Channel.total]
    have hRegroup := C.regroup X Y 1
    simp only [Channel.total, mul_one] at hRegroup
    rw [hjoint, hBranch, hY, hRegroup, C.logical]

open QG.ScalarModel.Null QG.Canonical.Null

theorem writerMarkRead_exists
    {e : QG.Canonical.Background x} {χ : Test} {b C : ℝ} {H : Harmonics}
    {S : History → Tangent} {P : QG.Canonical.Stations.Prior e χ b H} {A : QG.Canonical.Stations.Slots P k} {θ : P.box}
    {E : Code k C₅}
    (W : QG.Canonical.Stations.Writer w S P A E θ L C) (t : ℝ)
    (F : Frame w k L (fun i s => QG.Canonical.Stations.held S P θ L t (A.sample θ i s))
      (QG.Canonical.Stations.atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t))
    (hC : FiveCode C₅) (Q : Mask) (hQ : Q.card = 3) :
    Nonempty (QG.Canonical.MarkRead.Read F W.lab E Q (QG.Canonical.Stations.markAlgebra W t Q)) :=
  stationMarkRead_exists F W.lab E hC Q hQ

end QG.Scalar.Measurements.Stations
