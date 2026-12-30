import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingForcedRates
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledArm
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredOrbit

/-! Uniform grazing rates on the registered prior with forcing on the installed time interval. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Labels QG.Canonical
open Canonical.Stations Canonical.StationSources Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingAmbient
open ScalarModel.Stations (Record)

set_option autoImplicit false

open private PilotGrazingInstalledBank.widen from QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledArm

/-- Choose the common orbit cap before the seed box and the rate constant
before the plan, record, and forcing strip. -/
theorem pilotGrazingInstalledRates {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {F : EinsteinFlow c} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param} (B : SeedBox e hχ b τ center),
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {H : Harmonics} {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ (cost : Fin 6 → PilotGrazingInstalledCosts) {M : ℝ}, 1 ≤ M →
    ∃ A ≥ M, ∀ {w : Field x} {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C)
      (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
    0 < L → 0 < N → 1 ≤ T.K i → T.sites i r = .grazing y p u date E →
    ∀ {dilation width err : ℝ} {rawBand : Annulus} {ι : Bool → Type} {G : ∀ side, ι side → TT},
    err ≤ T.localizationError →
    (∀ side, PilotGrazingInstalledBank (cost i) N C L (T.K i) dilation
      (C*(T.arms i r).P) width err (y (date side)) (p (date side)) rawBand (T.bands i) (G side) (E side)) →
    let z := energyData c (seedLabel c χ (T.predict i r).val)
    ∀ {R : ℝ}, R ≤ C → ∀ {f : Amp}, AmpCore c f → normAmp f ≤ M*pilotDecay N (-(9/8)) → normAmp (toAmp c f) ≤ R →
    Amplitude (toAmp c (toAmp c f)) → normAmp (toAmp c (toAmp c f)) ≤ M*pilotDecay N (-(9/8)) →
    Amplitude (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) →
    normAmp (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) ≤ M*pilotDecay N (-(9/4)) →
    (∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = pilotGrazingFlightCoefficients S (T.predict i r) (E side) (T.K i) f t) →
    ∀ {t₀ : ℝ}, T.finish < t₀ → t₀ ≤ τ →
    ∀ {v force : ℝ → Amp}, (∀ s, |s| < t₀ → SmoothEnergy (v s)) →
    (∀ s, |s| < t₀ → SmoothEnergy (force s)) →
    (∀ m, ContinuousOn (coordinates m ∘ force) (Ioo (-t₀) t₀)) →
    (∀ s, |s| < t₀ → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (force s)) s) →
    normAmp (v 0 - f) ≤ M*pilotDecay N 6 →
    (∀ s, |s| < t₀ → normAmp (force s) ≤ M*pilotDecay N 6) →
    (∀ side t, t ∈ bumpDates u (date side) →
      ∃ a : Fin (E side).n → Bool → ℝ,
        normAmp (v t - grazingEnergySynthesis (E side) (T.K i) a) ≤ M*pilotDecay N 6) →
    pairedFlight S T i r ∧
    (∀ side t, t ∈ bumpDates u (date side) →
      let a := grazingEnergySynthesis (E side) (T.K i) ((E side).coefficients t)
      normAmp a ≤ A*pilotDecay N (-(9/8)) ∧ normAmp (a - energyFlight F z 0 t f) ≤ A*pilotDecay N 6) ∧
    (∀ side, ∃ (d ε : ℝ) (band : Annulus) (ι : Type) (G : ι → TT),
      PilotGrazingInstalledBank (cost i) N C L (T.K i) d (C*(T.arms i r).P)
        ε T.localizationError (y (date side)) (p (date side)) band (T.bands i) G (E side)) ∧
    ∃ g : Amp, Amplitude g ∧ normAmp g ≤ R ∧
      Amplitude (weightedAmp g (fun k => 1+b*‖k‖)) ∧
      normAmp (weightedAmp g (fun k => 1+b*‖k‖)) ≤ A*pilotDecay N (-(9/4)) ∧
      ∀ side t, t ∈ bumpDates u (date side) →
        (E side).coefficients t = grazingTransportedCoefficients S T i r (E side) g t ∧
        normAmp ((T.arms i r).axis t - (S [(P.z (T.predict i r).val,t)]).direct g) ≤ A*pilotDecay N 2 := by
  obtain ⟨d, A₀, δ, cap, W, hδ, hStrip, hCap, orbit⟩ := pilotGrazing_orbitCap F hτ
  refine ⟨cap, hCap, ?_⟩
  intro χ hχ b center B hSmall H C₀ V I hI P cost M hM
  have hRates (j : Fin 6) := pilotGrazing_forcedRates_short hF W hτ
    (zero_lt_one.trans_le hM) (cost j)
  choose bound hBound rates using hRates
  let A := M + ∑ j, bound j
  have hNonneg (j : Fin 6) : 0 ≤ bound j := zero_le_one.trans (hBound j)
  have hMA : M ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hNonneg j)
  have hBA (j : Fin 6) : bound j ≤ A := by
    exact (Finset.single_le_sum (f := bound) (fun k _ => hNonneg k)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (zero_le_one.trans hM))
  refine ⟨A, hMA, ?_⟩
  intro w N L C T i r y p u date E hL hN hK site dilation width err rawBand ι G hErr banks z
    R hRC f hf hFNorm hR hDouble hDoubleNorm hWeighted hWeightedNorm coeff
    t₀ hFinish hTime v force hv hForce hCont hDer initial forcing approx
  have hLabel := B.pilotGrazing_priorLabel hτ V hI (T.predict i r)
  have hPrior := B.pilotGrazing_priorTime hτ V hI
  have hz : SmoothEnergy z ∧ xNorm 6 z ≤ δ ∧
      ∀ s, |s| ≤ τ → xNorm 6 (F.flow z s) ≤ δ := by
    have hMember : (T.predict i r).val ∈ closedBall center B.r := (T.predict i r).property
    have hSeed := B.label (T.predict i r).val (B.covers hMember)
    have hData := hSmall (T.predict i r).val hMember
    rw [hSeed] at hData
    exact orbit (seedLabel c χ (T.predict i r).val) hData
  have banks' (side : Bool) := PilotGrazingInstalledBank.widen (banks side) hErr
  obtain ⟨hFlight, hRate⟩ := rates i T i r hδ hStrip hPrior hL hN hK hLabel site
    banks' hz.1 hz.2.1 hz.2.2 hf hFNorm (hR.trans hRC) hDouble hDoubleNorm coeff
    hFinish hTime hv hForce hCont hDer initial forcing approx
  have hWiden (exponent : ℝ) : bound i * pilotDecay N exponent ≤ A * pilotDecay N exponent :=
    mul_le_mul_of_nonneg_right (hBA i) (pilotDecay_pos hN exponent).le
  refine ⟨hFlight, ?_, fun side => ⟨dilation, width, rawBand, ι side, G side, banks' side⟩, ?_⟩
  · intro side t ht
    obtain ⟨hValue, hError, _⟩ := hRate side t ht
    exact ⟨hValue.trans (hWiden _), hError.trans (hWiden _)⟩
  · refine ⟨toAmp c f, hf.2, hR, hWeighted, hWeightedNorm.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right hMA (pilotDecay_pos hN _).le
    · intro side t ht
      exact ⟨coeff side t ht, (hRate side t ht).2.2.trans (hWiden _)⟩

end QG.Scalar.Measurements.Stations
