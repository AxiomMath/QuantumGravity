import QG.Canonical.NativePilot
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredJetVelocity
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredJetInput

/-! Compression jets on the registered pilot, uniformly in the record and schedule. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Boson.Labels Canonical.Stations Canonical.StationSources
open QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (Record)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingScale_data from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {F : EinsteinFlow c} {S : History → Tangent}

/-- Both closed powered supports lie in the open interval of the
registered singleton. A grazing row has a strictly earlier arm even
when the schedule's ready date is zero. -/
theorem pilotGrazing_registeredJetDates {H : Harmonics} {b : ℝ} {χ : Test}
    {P : Prior e χ b H} {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C)
    {i : Fin 6} {r : Record} {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E) :
    ∀ side, bumpDates u (date side) ⊆ Ioo 0 P.time := by
  have hi := (grazingScale_data i r site).1
  have hFirst : (0 : Fin 6) < i := by
    change 0 < i.val
    omega
  have hStart : 0 < (T.arms i r).start :=
    ((T.limits.1.trans ((T.limits.2.2 0 r).1)).trans_lt (T.arms 0 r).forward).trans_le
      (T.schedule r 0 i hFirst)
  have hStop : (T.arms i r).stop < P.time := (T.limits.2.2 i r).2.1.trans_lt T.limits.2.1
  intro side t ht
  have h := ((grazingWindow_data T i r site).1 side).2.1 ht
  exact ⟨hStart.trans_le h.1,h.2.trans_lt hStop⟩

/-- The two synthesis constants and the singleton bound are chosen before
the plan. The second conclusion uses the ordinary norm of the specific
shared input to price the compression independently of the cap. -/
theorem pilotGrazing_registeredCompressionJets (hF : QG.Scalar.Integration.PilotBounds F e S)
    (costs : PilotGrazingInstalledCosts) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
      ∀ {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
        (T : PilotPlan w P N L C), 0 < L →
      ∀ {i : Fin 6} {r : Record} {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
        {E : Bool → BumpFrame w}, T.sites i r = .grazing y p u date E →
      (∀ side, GrazingTensorHigh (E side) (T.K i) costs.high) →
      (∀ side, GrazingTensorInfrared (E side) (T.K i) costs.infrared) →
      (pairedFlight S T i r → Nonempty (GrazingCompressionJets (T.arms i r) u date E C (T.K i)
        (2 * (M * C) * Real.sqrt C) (2 * (D * C) * Real.sqrt C))) ∧
      (∀ {f : Amp} {U : ℝ}, Amplitude f → normAmp f ≤ U →
        (∀ side t, t ∈ bumpDates u (date side) →
          (E side).coefficients t = grazingTransportedCoefficients S T i r (E side) f t) →
        Nonempty (GrazingCompressionJets (T.arms i r) u date E C (T.K i)
          (2 * (M * U) * Real.sqrt C) (2 * (D * U) * Real.sqrt C))) := by
  let J₀ := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
  let M₀ := J₀ * (costs.high + 1)
  let M₁ := J₀ * (costs.high^2 + costs.high)
  have hHigh := costs.high_nonneg
  have hInfrared := costs.infrared_nonneg
  obtain ⟨Bvelocity,hBV,velocity⟩ := pilotGrazing_registeredAxisRate hF
    (show 0 ≤ M₀ by dsimp [M₀,J₀]; positivity) (show 0 ≤ M₁ by dsimp [M₁,J₀]; positivity)
  obtain ⟨B,hB,transport⟩ := stationPrior_transport hF
  let Bvalue := (2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar) * (Real.sqrt costs.high + costs.infrared)
  have hValue : 0 ≤ Bvalue := by dsimp [Bvalue]; positivity
  refine ⟨Bvalue * B,Bvelocity * B,mul_nonneg hValue (zero_le_one.trans hB),
    mul_nonneg hBV (zero_le_one.trans hB),?_⟩
  intro H b χ P N L C T hL i r y p u date E site high infrared
  let θ := T.predict i r
  let z := P.z θ.val
  have hK := grazingCarrier_positive site
  have hDates := pilotGrazing_registeredJetDates T site
  obtain ⟨Kt,horizon,hTime,I⟩ := stationPrior_interval hF θ
  have hLo : -horizon ≤ (0 : ℝ) := neg_nonpos.mpr (P.future.1.le.trans hTime)
  obtain ⟨hTransport,hStrong⟩ := transport θ
  have hBounded t (ht : t ∈ Icc 0 P.time) a ha := ((hTransport t ht).1.2 a ha).1
  have hMatched t (ht : t ∈ Icc 0 P.time) := (hTransport t ht).2
  have hAxes (side : Bool) := ((grazingWindow_data T i r site).1 side).2.2.2.2.1
  have hSynth (side : Bool) (v : Fin (E side).n → Bool → ℝ) :=
    grazingSynthesis_of_tensorBounds (E side) hL hK hHigh hInfrared (hAxes side) (high side) (infrared side) v
  have values (side : Bool) (v : Fin (E side).n → Bool → ℝ) :
      normAmp (PilotSettings.synthesis ((E side).q (T.K i)) ((E side).p (T.K i)) v) ≤
        Bvalue * ‖grazingQuadratureVector v‖ := (hSynth side v).1
  have velocities (side : Bool) (t : ℝ) (ht : t ∈ bumpDates u (date side))
      (v : Fin (E side).n → Bool → ℝ) :
      let G := grazingAxisRate F z (E side) (T.K i) t
      normAmp (PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
        (Bvelocity * T.K i) * ‖grazingQuadratureVector v‖ :=
    velocity θ (E side) (Ioo_subset_Icc_self (hDates side ht)) hK.le v (hSynth side v).2.1 (hSynth side v).2.2
  refine ⟨fun flight => ?_,fun hf hU coeff => ?_⟩
  · exact grazingCompressionJets_of_frameVelocity F S site flight I hLo hTime hDates hB hValue hBV
      hBounded hMatched hStrong values velocities
  · exact grazingCompressionJets_of_boundedFrameInput F S site hf hU coeff I hLo hTime hDates hB hValue hBV
      hBounded hMatched hStrong values velocities

/-- The grazing hypothesis of `stationPrices_of_geometry` on every
authorized prefix. The installed costs and the independently bounded
packet norms are fixed before the schedule and the common cap. -/
theorem pilotGrazing_registeredBudgetJets (hF : QG.Scalar.Integration.PilotBounds F e S)
    (costs : Fin 6 → PilotGrazingInstalledCosts) (U : Fin 6 → ℝ) (hU : ∀ i, 0 ≤ U i) :
    ∃ M D : Fin 6 → ℝ, (∀ i, 0 ≤ M i) ∧ (∀ i, 0 ≤ D i) ∧
      ∀ {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
        (T : PilotPlan w P N L C), 0 < L →
      let offset := fun i => 2 * (M i * U i) * Real.sqrt C
      let slope := fun i => 2 * (D i * U i) * Real.sqrt C
      (∀ i, 0 ≤ offset i) ∧ (∀ i, 0 ≤ slope i) ∧
      ((∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
        ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
        T.sites i r.val = .grazing y p u date E →
        (∀ side, ∃ (d ε : ℝ) (rawBand : Annulus) (ι : Type) (G : ι → TT),
          PilotGrazingInstalledBank (costs i) N C L (T.K i) d (C*(T.arms i r.val).P)
            ε T.localizationError (y (date side)) (p (date side)) rawBand (T.bands i) G (E side)) ∧
        (∃ f : Amp, Amplitude f ∧ normAmp f ≤ U i ∧
          ∀ side t, t ∈ bumpDates u (date side) → (E side).coefficients t =
            grazingTransportedCoefficients S T i r.val (E side) f t)) →
      ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date E →
        Nonempty (GrazingCompressionJets (T.arms i r.val) u date E C (T.K i) (offset i) (slope i))) := by
  choose M D hM hD jets using fun i => pilotGrazing_registeredCompressionJets (w := w) hF (costs i)
  refine ⟨M,D,hM,hD,?_⟩
  intro H b χ P N L C T hL offset slope
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · dsimp only [offset]
    exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (hM i) (hU i))) (Real.sqrt_nonneg _)
  · dsimp only [slope]
    exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (hD i) (hU i))) (Real.sqrt_nonneg _)
  · intro supplied i r hAuth y p u date E site
    obtain ⟨banks,f,hf,hfU,coeff⟩ := supplied i r hAuth site
    have hSpectra side : GrazingTensorHigh (E side) (T.K i) (costs i).high ∧
        GrazingTensorInfrared (E side) (T.K i) (costs i).infrared := by
      obtain ⟨_,_,_,_,_,bank⟩ := banks side
      exact ⟨bank.high,bank.infrared⟩
    exact (jets i T hL site (fun side => (hSpectra side).1) (fun side => (hSpectra side).2)).2 hf hfU coeff

end QG.Scalar.Measurements.Stations
