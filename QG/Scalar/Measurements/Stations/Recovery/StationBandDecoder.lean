import QG.Scalar.Measurements.Stations.Recovery.StationBandRead
import QG.Scalar.Measurements.Stations.Recovery.StationBandPortTest
import QG.Scalar.Measurements.Stations.Recovery.StationDecoderBlock

/-! A single family of local decoders with a bandwise occupation readout. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {N : ℕ} {k : Scale N} {C₅ : Encoder}
    {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
    {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
    {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C}
    {D : Reader w S A T} {E : Code k C₅} {M Q : Mask}

/-- The logical test, message and failure on each public record use the
same number split and the undo of this particular local decoder. -/
structure StationBandDecoder (d : ReadDecoder D E M Q) where
  read : StationBandRead C₅ k Q
  factor : SurvivorReceiverFactors A.layout Q D.ports D.record
  logical : ∀ X r, D.blockRead (oneKraus (D.record.right.pull (unitaryOp d.undo))
    (d.checked.inner.pull X)) r =
    pullOp d.undo (factor.equipment.split.left.pull (read.split.left.pull X))
  message : ∀ X r, D.blockRead (oneKraus (D.record.right.pull (unitaryOp d.undo))
    (d.checked.message X)) r = pullOp d.undo (factor.equipment.split.left.pull
      (read.split.left.pull (isometry d.checked.outer (d.checked.code.left.pull X))))
  failed : ∀ r, D.blockRead (oneKraus (D.record.right.pull (unitaryOp d.undo))
    d.checked.failed) r =
    pullOp d.undo (factor.equipment.split.left.pull (read.split.left.pull (1-d.checked.project)))

namespace StationBandDecoder

variable {d : ReadDecoder D E M Q} (R : StationBandDecoder d)

def test (X : Op (Logical k)) : Op D.lab.equipment :=
  pullOp d.undo (R.factor.equipment.split.left.pull (R.read.split.left.pull X))

def unit (j : Fin k.s) (a b : StationBandBits k) : Op D.lab.equipment :=
  R.test (stationLogicalUnit (stationBandBits k) j a b)

theorem product :
    let e := stationBandBits k
    (∀ i h, R.test (mu i h) =
      ((Finset.univ : Finset (Fin k.s)).toList.map fun j => R.unit j (e i j) (e h j)).prod) ∧
    (∀ j a b, ∀ X : Op D.lab.equipment,
      (∀ t : A.layout.Ports, t.2.1 = j → ∀ n m, Commute X (stationNumberMove D.ports t n m)) →
      Commute X (R.unit j a b)) :=
  stationBandPortTest R.read.basis R.read.split R.read.product D.ports R.factor.equipment
    d.undo d.passive

end StationBandDecoder

/-- Choose the actual channel and all its band tests before the trial,
uniformly in the writer, the true parameter and the public record. -/
theorem stationBandDecoders (D : Reader w S A T) (E : Code k C₅) (hC : FiveCode C₅) :
    ∃ decode : TripleDecoders D E, ∀ M Q hd hs hc,
      Nonempty (StationBandDecoder (decode M Q hd hs hc)) := by
  have select (M Q : Mask) (hc : Q.card = 3) :
      ∃ d : ReadDecoder D E M Q, Nonempty (StationBandDecoder d) := by
    obtain ⟨R⟩ := stationBandRead_exists C₅ hC k Q hc
    obtain ⟨F,d,hLogical,hMessage,hFailed⟩ := stationDecoderBlock D E M Q hc R.split R.entry
    exact ⟨d,⟨R,F,hLogical,hMessage,hFailed⟩⟩
  exact ⟨fun M Q _ _ hc => (select M Q hc).choose,
    fun M Q _ _ hc => (select M Q hc).choose_spec⟩

end QG.Scalar.Measurements.Stations
