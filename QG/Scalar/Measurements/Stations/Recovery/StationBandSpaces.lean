import QG.Scalar.Measurements.Survey.Rim.PilotAngularReturn
import QG.Scalar.Measurements.Stations.Recovery.PilotBandFrame
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredJets

/-! A common family of ordinary one-particle spaces for the writing,
receiving and pilot factors. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical.Stations Canonical.StationSources Canonical.StationFlags
open ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
  {S : History → Tangent} {χ : Test} {b K C L : ℝ} {P : Prior e χ b modes} {N : ℕ}

/-- Use one space per data band and one per pilot, with both endpoints
of a long flight in its single pilot space. -/
theorem StationAzimuthBasis.separated (B : StationAzimuthBasis modes)
    (T : PilotPlan w P N L C) {q : Finset ℕ} (hq : ∀ i, Disjoint q (T.bands i).band)
    {a : ℝ} (ha : 0 < a) (s : ℕ) :
    let V := Sum.elim (fun i : Fin s => B.space q (stationAzimuthWindow N a i))
      (fun i => B.space (T.bands i).band univ)
    Pairwise fun i j => V i ⟂ V j := by
  intro V i j hne
  cases i with
  | inl i =>
    cases j with
    | inl j => exact B.space_orthogonal (.inr (stationAzimuthWindow_disjoint N ha
        (fun h => hne (congrArg Sum.inl h))))
    | inr j => exact B.space_orthogonal (.inl (hq j))
  | inr i =>
    cases j with
    | inl j => exact B.space_orthogonal (.inl (hq i).symm)
    | inr j => exact B.space_orthogonal (.inl (T.angularSeparated
        (fun h => hne (congrArg Sum.inr h))))

/-- The ordinary returned frame of one endpoint before correction. -/
def pilotBandAxes (U : Tangent) (E : BumpFrame w) (k : ℝ) (j : AxisIndex (Fin E.n)) : Amp :=
  U.inverse (if j.2 then E.p k j.1 else E.q k j.1)

/-- The endpoint bound uses the uniform spectral bounds of the installed
tensor banks. The same space controls the driven axis and every column. -/
theorem StationAngularTransport.pilotFrames (h : StationAngularTransport S P K)
    (costs : PilotGrazingInstalledCosts) :
    ∃ M ≥ (0:ℝ), ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C), 0 < L →
    ∀ (B : StationAzimuthBasis modes) (i : Fin 6) (r : Record) (β : P.box),
      returnedBand S T i r β →
      let V := B.space (T.bands i).band univ
      let a := fun t => ampLp (returnedAxis S P (T.arms i r) β.val t)
      (∀ f y p, T.sites i r = .rim f y p → ∀ t ∈ tsupport (T.arms i r).h,
        ‖a t - V.starProjection (a t)‖ ≤ T.localizationError) ∧
      ∀ y p u date E, T.sites i r = .grazing y p u date E →
        ∀ side t, t ∈ bumpDates u (date side) →
        ‖a t - V.starProjection (a t)‖ ≤ T.localizationError ∧
        ((E side).n:ℝ) ≤ C*(N:ℝ)^(3/4:ℝ) ∧
        (GrazingTensorHigh (E side) (T.K i) costs.high →
          GrazingTensorInfrared (E side) (T.K i) costs.infrared →
          let g := pilotBandAxes (S [(P.z β.val,t)]) (E side) (T.K i)
          Shift (fun j => g (j,false)) (fun j => g (j,true)) ∧
          ∀ j, normAmp (g j) ≤ K*M ∧
            ‖ampLp (g j) - V.starProjection (ampLp (g j))‖ ≤ T.localizationError) := by
  obtain ⟨M,hM,hFrame⟩ := pilotBandFrame (w := w) costs
  refine ⟨M,hM,?_⟩
  intro N L C T hL B i r β hBand V a
  unfold returnedBand at hBand
  dsimp only at hBand
  constructor
  · intro f y p hSite t ht
    rw [hSite] at hBand
    exact B.angularTail (hBand t ht)
  intro y p u date E hSite side t ht
  rw [hSite] at hBand
  obtain ⟨hAxis,hSlots⟩ := hBand side t ht
  have hEnd := (grazingWindow_data T i r hSite).1 side
  refine ⟨B.angularTail hAxis,hEnd.2.2.2.1,?_⟩
  intro hHi hLo g
  have ht' := Ioo_subset_Icc_self (pilotGrazing_registeredJetDates T hSite side ht)
  obtain ⟨hShift,hSize⟩ :=
    hFrame _ hL (grazingCarrier_positive hSite) hEnd.2.2.2.2.1 hHi hLo (h β t ht').1
  refine ⟨hShift,?_⟩
  rintro ⟨j,_|_⟩
  · exact ⟨(hSize j).1,B.angularTail (hSlots j).1⟩
  · exact ⟨(hSize j).2,B.angularTail (hSlots j).2⟩

end QG.Scalar.Measurements.Stations
