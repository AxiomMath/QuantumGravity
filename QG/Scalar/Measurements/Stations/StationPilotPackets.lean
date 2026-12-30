import QG.Scalar.Measurements.Stations.StationRegisteredPrices
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingImpulseRate

/-! One installed endpoint bank and one transported packet for costs,
forced displacements and the physical flight comparison. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (Record)
open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
    {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {S : History → Tangent}
    {N : ℕ} {L C R M : ℝ} {T : PilotPlan w P N L C}
    {cost : Fin 6 → PilotGrazingInstalledCosts}

/-- The ordinary and physical comparisons use only the high and infrared
constants, simultaneously on all arms. The individual banks keep their
own normalization, Gram bound and tails. -/
def stationPilotSpectra (cost : Fin 6 → PilotGrazingInstalledCosts) :
    PilotGrazingInstalledCosts :=
  { cost 0 with
    high := ∑ i, (cost i).high
    infrared := ∑ i, (cost i).infrared
    high_nonneg := Finset.sum_nonneg fun i _ => (cost i).high_nonneg
    infrared_nonneg := Finset.sum_nonneg fun i _ => (cost i).infrared_nonneg }

/-- At each endpoint the actual finite bank is installed with the
coefficient path of the given initial packet. Both endpoint errors refer
to this packet and to the predicted member. -/
def StationPilotPackets (S : History → Tangent) (T : PilotPlan w P N L C)
    (cost : Fin 6 → PilotGrazingInstalledCosts) (R M : ℝ) : Prop :=
  ∀ i r, ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
    T.sites i r = .grazing y p u date E →
    (∀ side, ∃ (d ε : ℝ) (rawBand : Annulus) (ι : Type) (G : ι → TT),
      PilotGrazingInstalledBank (cost i) N C L (T.K i) d (C*(T.arms i r).P)
        ε T.localizationError (y (date side)) (p (date side)) rawBand (T.bands i) G (E side)) ∧
    ∃ f : Amp, Amplitude f ∧ normAmp f ≤ R ∧
      Amplitude (weightedAmp f (fun k => 1+b*‖k‖)) ∧
      normAmp (weightedAmp f (fun k => 1+b*‖k‖)) ≤ M*pilotDecay N (-(9/4)) ∧
      ∀ side t, t ∈ bumpDates u (date side) →
        (E side).coefficients t = grazingTransportedCoefficients S T i r (E side) f t ∧
        normAmp ((T.arms i r).axis t - (S [(P.z (T.predict i r).val,t)]).direct f) ≤
          M*pilotDecay N 2

theorem StationPilotPackets.budget (h : StationPilotPackets S T cost R M) :
    ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date E →
      (∀ side, ∃ (d ε : ℝ) (rawBand : Annulus) (ι : Type) (G : ι → TT),
        PilotGrazingInstalledBank (cost i) N C L (T.K i) d (C*(T.arms i r.val).P)
          ε T.localizationError (y (date side)) (p (date side)) rawBand (T.bands i) G (E side)) ∧
      (∃ f : Amp, Amplitude f ∧ normAmp f ≤ R ∧
        ∀ side t, t ∈ bumpDates u (date side) → (E side).coefficients t =
          grazingTransportedCoefficients S T i r.val (E side) f t) := by
  intro i r _ y p u date E site
  obtain ⟨bank,f,hf,hR,_,_,path⟩ := h i r.val site
  exact ⟨bank,f,hf,hR,fun side t ht => (path side t ht).1⟩

theorem StationPilotPackets.force (h : StationPilotPackets S T cost R M) :
    ∀ i r, ∀ {y p u date E}, T.sites i r = .grazing y p u date E →
      (∀ side, GrazingTensorHigh (E side) (T.K i) (stationPilotSpectra cost).high ∧
        GrazingTensorInfrared (E side) (T.K i) (stationPilotSpectra cost).infrared) ∧
      ∃ f : Amp, Amplitude f ∧ normAmp f ≤ R ∧
        ∀ side t, t ∈ bumpDates u (date side) →
          (E side).coefficients t = grazingTransportedCoefficients S T i r (E side) f t := by
  intro i r y p u date E site
  obtain ⟨banks,f,hf,hR,_,_,path⟩ := h i r site
  refine ⟨?_,f,hf,hR,fun side t ht => (path side t ht).1⟩
  intro side
  obtain ⟨_,_,_,_,_,bank⟩ := banks side
  have hHigh : (cost i).high ≤ (stationPilotSpectra cost).high :=
    Finset.single_le_sum (f := fun j => (cost j).high) (fun j _ => (cost j).high_nonneg)
      (Finset.mem_univ i)
  have hInfra : (cost i).infrared ≤ (stationPilotSpectra cost).infrared :=
    Finset.single_le_sum (f := fun j => (cost j).infrared) (fun j _ => (cost j).infrared_nonneg)
      (Finset.mem_univ i)
  constructor
  · intro v
    exact (bank.high v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (cost i).high_nonneg hHigh 2) (sq_nonneg _)) (Real.sqrt_nonneg _))
  · intro v
    exact (bank.infrared v).trans (mul_le_mul_of_nonneg_right hInfra (Real.sqrt_nonneg _))

theorem StationPilotPackets.traces {Φ : Geometry.EinsteinFlow c}
    (h : StationPilotPackets S T cost R M) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (hR : 0 ≤ R) (hL : 0 < L) (hN : 0 < N)
    {B : ℝ} (hB : ∀ s, |T.design.saturation s| ≤ B)
    {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hK : ∀ i, T.K i = κ i * ScalarModel.Stations.frequency N i)
    (rim : ∀ i : Fin 6, i.val < 2 → ∀ r,
      stationRimOffset (T.arms i r) pilotChosenPulse_train (T.design.offset i)) :
    AuthorizedSwitchTraces T := by
  obtain ⟨A,D,_,_,jets⟩ :=
    pilotGrazing_registeredBudgetJets (w := w) hΦ cost (fun _ => R) (fun _ => hR)
  obtain ⟨hOffset,hSlope,hGrazing⟩ := jets T hL
  have hCarrier (i : Fin 6) (hi : 2 ≤ i.val) : T.K i ≤ κ i * (N:ℝ) ^ (9/4:ℝ) := by
    rw [hK,ScalarModel.Stations.frequency,ite_eq_right (not_lt_of_ge hi)]
  refine (pilotVariation_of_profiles hL hN
    (fun i => pilotChosenPulse_train.offsetProfile (T.design.offset i)) hB
    (fun i => 2 * (A i * R) * Real.sqrt C) (fun i => 2 * (D i * R) * Real.sqrt C)
    κ hOffset hSlope (fun i => (hκ i).le) hCarrier ?_ (hGrazing h.budget)).1
  intro i r _ f y p site
  exact stationRimOffset.toProfile hL (rim i (rimWindow_variation_data i r.val site).1 r.val)

end QG.Scalar.Measurements.Stations
