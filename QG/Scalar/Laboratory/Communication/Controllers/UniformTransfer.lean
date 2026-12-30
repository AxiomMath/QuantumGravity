import QG.Scalar.Laboratory.Communication.Offers.StageTransfer
import QG.Scalar.Laboratory.Communication.Controllers.UniformEntrance
import QG.Scalar.Laboratory.Communication.Controllers.UniformFrame
import QG.Scalar.Laboratory.Communication.Controllers.UniformRowPrice
import QG.Scalar.Laboratory.Communication.Controllers.RetainDesign

/-! The entire inserted family is tested at the elementary boundary.
At the later registration the working gauge cancels the chart change.
The lift and its centre error use the actual clock and projection. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (centres Envelopes Forty)
open Scattering.RadialRegistration (base)
open private Registration.entranceBandReader from QG.Scalar.Laboratory.Communication.Controllers.UniformEntrance
open private centreColumnError_four_mul from QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingReset

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {c : Constants} {k j : ℕ}

private theorem Registration.pullback (r : Registration c) (S : Sectors r.x.H)
    (T : r.x.H.E →L[ℂ] FrameSpace r.x.H) (E : Envelopes) (G : Unitary r.x.H r.x.H) :
    insertedPullback r.x S j T E G =
      insertedPullback (base c) S j T E (G.trans (r.x.J.symm.trans (base c).J)) := by
  apply ContinuousLinearMap.ext
  intro v
  let V := S.scaling (physicalS j)
  let z := insertPacket T E j (V v)
  change V.symm (G.symm (r.x.J z)) =
    V.symm (G.symm (r.x.J ((base c).J.symm ((base c).J z))))
  exact congrArg (fun u : (base c).H.E => V.symm (G.symm (r.x.J u)))
    ((base c).J.symm_apply_apply z).symm

/-- The compact commutator test precedes both the field registration
and the choice of gauge for the registered working modes. -/
theorem StageDesign.uniform_transferable (A : StageDesign (baseField c) k)
    {B : ℝ} (hB : 0 < B) :
    ∃ ξ > (0 : ℝ), ∀ b : Budget k, b.width ≤ ξ →
      ∀ᶠ j in atTop, ∀ r : Registration c, (r.design A).Transferable b j (4 * B) := by
  let F := insertedOperators A.E A.F (baseField c)
  have hCompact := A.K.eventually_workingFlight_error A.encoding (baseField c) F
    (insertedOperators_norm A.E A.F (baseField c))
    (fun b v => insertedOperators_commute A.E A.F (baseField c) b (A.E.D.V 0 v)) hB
  obtain ⟨L₀, _, hLip⟩ := uniform_dialAt_lipschitz (PresetScale.unit_fock A.E) A.K.conjugate
  obtain ⟨ξ, hξ, hInsert⟩ := eventually_insertedCentre_of_lipschitz (k := k) L₀ hB
  refine ⟨ξ, hξ, fun b hb => ?_⟩
  filter_upwards [eventually_separatedBands (base c), hCompact, hInsert] with j hs hFlight hEntry
  intro r E U hD hU hTriangle hPacket hDrive W P hq hp hFrames G hG
  let E₀ := r.before E
  let U₀ := r.baseBand (A₀ := E₀.modes) rfl rfl U
  have hD₀ := r.before_ordinary A.E E hD
  have hRows := r.before_rows A.E E hD
  obtain ⟨T, hT⟩ := exists_bandReader (x := r.x) A.E.B
    (r.fock.trans (PresetScale.unit_fock A.E)) hs
  let Q := insertedPullback r.x A.E.B j T U.E G
  have hQ : Q ∈ F j := by
    obtain ⟨W₀, P₀, hq₀, hp₀⟩ := r.baseFrame E U P
    exact ⟨E₀, tolerance k, U₀, W₀, graphOrder k, P₀, _, T, hD₀, hq₀.trans hq,
      hp₀.trans hp, r.workingGauge E G hG, Registration.entranceBandReader r hT, r.pullback A.E.B T U.E G⟩
  obtain ⟨R, hR, hLift⟩ := exists_workingLift_centreColumnError (r.equipment A.E) E U.D
    (hU.trans hD) T U.E G (hT.insertedPullback_norm U.E G)
  have hL : ∀ X Y : Forty, ‖dialAt r.x j U.d (X + Y) - dialAt r.x j U.d X‖ ≤ L₀ * ‖Y‖ := by
    rw [hDrive]
    exact hLip j
  refine ⟨R, hR, ?_⟩
  intro s Z hZ t ht h hh a v hCost
  let τ := A.K.scaledPulse A.encoding j s
  let u (i : ℕ) := lowWait U centres h (Z (lowWait U centres (t + physicalS j) (τ.vec i)))
  have hInitial := hEntry b hb U hPacket hTriangle hL (q := graphOrder k)
    (by unfold graphOrder; omega) hT τ Z (returns_norm E.ordinaryRows_norm Z hZ)
    ht hh (hFrames s Z hZ t ht h hh) hCost
  refine centreColumnError_four_mul v _ _ hB.le hInitial ?_
  have hZ₀ : Z ∈ returns E₀.ordinaryRows := by rw [show E₀.ordinaryRows = _ from hRows]; exact hZ
  exact (hLift u (flightPhase j a) (flightPhase_norm j a)).trans_le
    (hFlight Q hQ E₀ U₀ hD₀ hTriangle hDrive Z hZ₀ s t ht h hh)

end QG.Scalar.Measurements.Laboratory
