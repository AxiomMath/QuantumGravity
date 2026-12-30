import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingLift
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingTransfer
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingFlightScale
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingReset
import QG.Scalar.Laboratory.Communication.WorkingSpace.InsertedPosition
import QG.Scalar.Laboratory.Communication.WorkingSpace.InsertedUnits
import QG.Scalar.Laboratory.Communication.Offers.StageDesign

/-! Physical comparisons at fixed stage. One remainder contraction
works at every date, on every guarded input and every signed return. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (centres)
open private centreColumnError_four_mul from QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingReset

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {k : ℕ}

/-- Transfer on all the actual covered installations of one design. -/
def StageDesign.Transferable (A : StageDesign w k) (b : Budget k) (j : ℕ) (B : ℝ) : Prop :=
  ∀ (E : Equipment w (physicalS j) (linkCount k)) (U : StockBand E.modes j (tolerance k)),
    E.D = ScaledSpares.stageOrdinary A.E E → U.D = E.D →
    U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = b.packet →
    U.d = carry (A.E.B.scaling (physicalS j)) A.K.d →
    ∀ {F : Canonical.Spares.Frame U.D A.H.m} (P : Frame U F (graphOrder k)),
      P.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) A.F.q →
      P.p = dilate (physicalS j) ∘ referenceP x (physicalS j) A.F.q A.F.p →
      CoveredFrames U 1 (A.K.scaledPulse A.encoding j) E.ordinaryRows →
      ∀ J : Unitary x.H x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes J →
        ∃ R : Op U.D.rem, ‖R‖ ≤ 1 ∧ ∀ s, WorkingTransfer U (graphOrder k) E.ordinaryRows
          (A.K.scaledPulse A.encoding j s) J R B

/-- The raw flight comparison is available at arbitrary fixed accuracy
before the slow calendar is selected. Only the position error costs width. -/
theorem StageDesign.eventually_transferable (A : StageDesign w k) {B : ℝ} (hB : 0 < B) :
    ∃ ξ > (0 : ℝ), ∀ b : Budget k, b.width ≤ ξ →
      ∀ᶠ j in atTop, A.Transferable b j (4 * B) := by
  let F := insertedOperators A.E A.F w
  have hCompact := A.K.eventually_workingFlight_error A.encoding w F
    (insertedOperators_norm A.E A.F w)
    (fun b v => insertedOperators_commute A.E A.F w b (A.E.D.V 0 v)) hB
  obtain ⟨ξ,hξ,hInsert⟩ := A.K.eventually_insertedCentre (k := k) hB
  refine ⟨ξ,hξ,fun b hb => ?_⟩
  filter_upwards [eventually_separatedBands x,hCompact,hInsert] with j hs hFlight hEntry
  intro E U hD hU hTriangle hPacket hDrive W P hq hp hFrames J hJ
  obtain ⟨T,hT⟩ := exists_bandReader A.E.B (PresetScale.unit_fock A.E) hs
  let Q := insertedPullback x A.E.B j T U.E J
  have hQ : Q ∈ F j :=
    ⟨E,tolerance k,U,W,graphOrder k,P,J,T,hD,hq,hp,hJ,hT,rfl⟩
  obtain ⟨R,hR,hLift⟩ := exists_workingLift_centreColumnError A.E E U.D (hU.trans hD)
    T U.E J (hT.insertedPullback_norm U.E J)
  refine ⟨R,hR,?_⟩
  intro s Z hZ t ht h hh a v hCost
  let τ := A.K.scaledPulse A.encoding j s
  let u (i : ℕ) := lowWait U centres h (Z (lowWait U centres (t + physicalS j) (τ.vec i)))
  have hInitial := hEntry b hb U hPacket hTriangle hDrive (q := graphOrder k)
    (by unfold graphOrder; omega) hT τ Z (returns_norm E.ordinaryRows_norm Z hZ)
    ht hh (hFrames s Z hZ t ht h hh) hCost
  refine centreColumnError_four_mul v _ _ hB.le hInitial ?_
  exact (hLift u (flightPhase j a) (flightPhase_norm j a)).trans_le
    (hFlight Q hQ E U hD hTriangle hDrive Z hZ s t ht h hh)

end QG.Scalar.Measurements.Laboratory
