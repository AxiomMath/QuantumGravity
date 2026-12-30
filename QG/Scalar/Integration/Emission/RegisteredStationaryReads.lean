import QG.Scalar.Integration.Emission.RegisteredStationaryPolygon
import QG.Scalar.Integration.Emission.RegisteredPolygonContinuation
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSignedAdmissionMeasurable
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces

/-! Continued columns and signed inverse reads on the same installed
stationary opening. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null
open QG.Canonical.BH.IdleLaw
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalPolygonRead (Coefficients)
open QG.Scalar.Microscopic.PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree Windows)
open QG.Scalar.Evaporation.ClockPolygonPlaces (keySection signedCoefficients resident_of_places spent_of_places)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} (A : Family B)
  {radius : Radius} {cal : Body.Calibration radius} {Y : Body.Assignment f cal}

set_option maxHeartbeats 1000000

/-- The installed finite signed admission supplies joint square integrability
on the original stationary opening. The same field has the entered-vector
bound on the probability Haar law times recoil volume. -/
theorem registeredStationaryPolygonContinued (key : Live B)
    (G : Feed cal (A.table.atKey key)) (v : x.H.E) (a : QG.Canonical.PartnerFrame.Signs)
    (z : ScalarModel.BH.IdleLaw.Slot) :
    ∃ h : MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2
        ((A.table.atKey key).frame.μ.prod (volume : Measure Four)),
      ‖h.toLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2)‖ ^ 2 ≤
        (∑ l : Option (A.table.atKey key).partnerFrame.Index, ‖G.place z l‖) ^ 2 *
          ((A.table.atKey key).orient : ℝ) * ‖v‖ ^ 2 := by
  have h := QG.Scalar.Microscopic.PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
    A.charts A.copy (late A.charts A.floor key) (A.atKey key) G v a z
  exact ⟨h, registeredPolygonFieldContinued_norm_sq_le G v a z h⟩

/-- The original stationary feed supplies the coefficient existence
premise on the same polygon measure as its residual clock cut. -/
theorem registeredStationaryPolygonSynthesis_of_windows (key : Live B)
    (G : Feed cal (A.table.atKey key)) (v : x.H.E) (z : ScalarModel.BH.IdleLaw.Slot)
    (hCut : Windows key.val G.bodies.C) :
    ∃ V : Coefficients (A.table.atKey key), CoefficientIdentity G v z V ∧
      ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ, ClockFree x key.val (V q) := by
  apply registeredStationaryPolygon_synthesis A key G v z _ hCut
  intro a
  exact (registeredStationaryPolygonContinued A key G v a z).choose

variable {D : Placement Y A.table} {L : Chart D}

/-- On the actual stationary link, one occupied placement supplies the
resident inverse with its bin restrictions and the spent inverse after
cancelling the original clock phase. The recoil columns are from that
placement on the original signed Haar sections. -/
theorem registeredStationaryPolygonReadAction (N : Link D L) (j : ℕ) (v : x.H.E)
    (hv : L.positive j v = v) :
    ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ key,
      let incident := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
      places (N.source key) (N.image key) incident (outputs key) ∧
      ∀ z : ScalarModel.BH.IdleLaw.Slot, ∀ᵐ g ∂(A.table.atKey key).frame.μ,
        ∃ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
          (∀ a, ⇑(u a) =ᵐ[volume] fieldContinued (N.source key) incident g a z) ∧
          ∀ a : QG.Canonical.PartnerFrame.Signs, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
            radialInverse N key z g a k η (outputs key) =
              let packed := (A.table.atKey key).packed
              let sectionAt := keySection packed (signedCoefficients key (N.source key) u k a)
              match z with
              | .resident _ _ _ => ∑ l, (packed.I l).indicator sectionAt η
              | .departed _ _ => sectionAt η := by
  obtain ⟨outputs, hSum, hPlaces⟩ := N.action j v hv
  refine ⟨outputs, hSum, fun key => ⟨hPlaces key, ?_⟩⟩
  intro z
  let incident := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
  have hKey := registeredStationaryPolygon_key_memLp A key
  cases z with
  | resident a m n => exact resident_of_places N key a m n incident (outputs key) hKey (hPlaces key)
  | departed a date => exact spent_of_places N key a date incident (outputs key) hKey (hPlaces key)

end QG.Scalar.Integration
