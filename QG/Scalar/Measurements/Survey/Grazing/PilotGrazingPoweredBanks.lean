import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual

/-! Actual singleton coefficients and the energy error on the two powered banks. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Boson.Labels Canonical.Stations Canonical.StationSources
open Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open ScalarModel.Stations (Record)
open private grazingEndpoint_laws grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingSynthesis_energy from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {L C : ℝ} {N : ℕ}
  {F : EinsteinFlow c} {S : History → Tangent}

/-- The two endpoint coefficient maps are evaluated on one registered
direct flight. The tensors and cut of each bank precede this choice. -/
def pilotGrazingFlightCoefficients (S : History → Tangent) (θ : P.box)
    (E : BumpFrame w) (K : ℝ) (f : Amp) (t : ℝ) : Fin E.n → Bool → ℝ :=
  PilotSettings.coordinates (E.q K) (E.p K) ((S [(P.z θ.val,t)]).direct (toAmp c f))

/-- Put the registered coefficients on the already chosen tensor list,
oscillator and total-number cut. -/
def pilotGrazingPoweredEndpoint (S : History → Tangent) (θ : P.box) (K : ℝ) (f : Amp)
    {m : ℕ} (G : Fin m → TT) (frame : OscFrame w (Fin m)) (cut : Op x.H) : BumpFrame w :=
  let E : BumpFrame w := ⟨m,G,frame,cut,0⟩
  { E with coefficients := pilotGrazingFlightCoefficients S θ E K f }

theorem pilotGrazingPoweredEndpoint_coefficients (S : History → Tangent) (θ : P.box)
    (K : ℝ) (f : Amp) {m : ℕ} (G : Fin m → TT) (frame : OscFrame w (Fin m)) (cut : Op x.H) :
    let E := pilotGrazingPoweredEndpoint S θ K f G frame cut
    E.coefficients = pilotGrazingFlightCoefficients S θ E K f := rfl

variable (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
  {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}

/-- The dates, transport equality and both cut identities are already
available on the registered arm, independently of the packet estimates. -/
theorem pilotGrazing_registeredPoweredFlight (hF : QG.Scalar.Integration.PilotBounds F e S) {D : ℝ}
    (hD : P.time ≤ D) (hLabel : P.z (T.predict i r).val = seedLabel c χ (T.predict i r).val)
    (site : T.sites i r = .grazing y p u date E)
    {f : Amp} (hf : AmpCore c f) (cap : normAmp (toAmp c f) ≤ C)
    (coeff : ∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = pilotGrazingFlightCoefficients S (T.predict i r) (E side) (T.K i) f t) :
    pairedFlight S T i r ∧
    (∀ side t, t ∈ bumpDates u (date side) → |t| < D) ∧
    (∀ side t, t ∈ bumpDates u (date side) →
      let z := energyData c (seedLabel c χ (T.predict i r).val)
      (S [(P.z (T.predict i r).val,t)]).direct (toAmp c f) =ᵐ[volume] toAmp c (F.tangent z f t)) ∧
    (∀ side t, t ∈ bumpDates u (date side) →
      (T.arms i r).cut t = (E side).cut ∧
      PilotSettings.linearCut (E side).frame ((E side).coefficients t) (C*(T.arms i r).P)
        (E side).cut ((E side).cut*(T.arms i r).generator t*(E side).cut) ∧
      ∀ n a, (E side).cut ((E side).frame.V n a) =
        if (∑ j, (n j : ℝ)) ≤ C*(T.arms i r).P then (E side).frame.V n a else 0) := by
  have hEnd := (grazingWindow_data T i r site).1
  have hLimits := T.limits
  have hdates side t (ht : t ∈ bumpDates u (date side)) : t ∈ Icc 0 (T.arms i r).stop := by
    obtain ⟨hStart,hStop⟩ := (hEnd side).2.1 ht
    exact ⟨hLimits.1.trans ((hLimits.2.2 i r).1.trans hStart),hStop⟩
  obtain ⟨_,_,transport⟩ := stationPrior_transport hF
  refine ⟨?_,?_,?_,?_⟩
  · unfold pairedFlight
    rw [site]
    exact ⟨toAmp c f,hf.2,cap,coeff⟩
  · intro side t ht
    rw [abs_of_nonneg (hdates side t ht).1]
    exact ((hdates side t ht).2.trans ((hLimits.2.2 i r).2.1)).trans_lt (hLimits.2.1.trans_le hD)
  · intro side t ht z
    have hDate := hdates side t ht
    have hPrior : t ∈ Icc 0 P.time := ⟨hDate.1,hDate.2.trans
      (((hLimits.2.2 i r).2.1).trans hLimits.2.1.le)⟩
    have h := ((transport (T.predict i r)).1 t hPrior).2 f hf
    simpa only [z, hLabel] using h
  · intro side t ht
    obtain ⟨hNumber,hDrive⟩ := grazingEndpoint_laws T i r site side
    exact ⟨(hDrive t ht).1,(hDrive t ht).2,hNumber⟩

/-- Apply the signed packet comparison using the two installed reciprocal
banks. The inputs about the approximate orbit are all at energy order zero. -/
theorem pilotGrazing_registeredPoweredBanks_of_forced_packet
    (hF : QG.Scalar.Integration.PilotBounds F e S) {d A δ D I R Q U : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hStrip : 4*D < F.time/δ)
    (hD : P.time ≤ D) (hL : 0 < L) (hR : 0 ≤ R)
    (hLabel : P.z (T.predict i r).val = seedLabel c χ (T.predict i r).val)
    (site : T.sites i r = .grazing y p u date E)
    {costs : PilotGrazingInstalledCosts} {dilation width : ℝ} {rawBand : Annulus}
    {ι : Bool → Type} {G : ∀ side, ι side → TT}
    (banks : ∀ side, PilotGrazingInstalledBank costs N C L (T.K i) dilation
      (C*(T.arms i r).P) width T.localizationError (y (date side)) (p (date side))
      rawBand (T.bands i) (G side) (E side))
    (orbit : let z := energyData c (seedLabel c χ (T.predict i r).val)
      SmoothEnergy z ∧ xNorm 6 z ≤ δ ∧ ∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ)
    {f : Amp} (hf : AmpCore c f) (hU : normAmp f ≤ U) (cap : normAmp (toAmp c f) ≤ C)
    (coeff : ∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = pilotGrazingFlightCoefficients S (T.predict i r) (E side) (T.K i) f t)
    {v force : ℝ → Amp} (hv : ∀ s, |s| < D → SmoothEnergy (v s))
    (hForce : ∀ s, |s| < D → SmoothEnergy (force s))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ force) (Ioo (-D) D))
    (hd : let z := energyData c (seedLabel c χ (T.predict i r).val)
      ∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
        (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
          coordinates m (force s)) s)
    (initial : normAmp (v 0 - f) ≤ I)
    (forcing : ∀ s, |s| < D → normAmp (force s) ≤ R)
    (approx : ∀ side t, t ∈ bumpDates u (date side) →
      ∃ a : Fin (E side).n → Bool → ℝ, normAmp (v t - grazingEnergySynthesis (E side) (T.K i) a) ≤ Q) :
    let z := energyData c (seedLabel c χ (T.predict i r).val)
    let J := 2*‖(Real.sqrt 2 : ℂ)⁻¹‖*Real.sqrt c.hbar*(costs.high+1)
    let B := 2*‖fieldScale c.hbar‖*(1 + Real.sqrt (((1/8:ℝ)⁻¹)^2 +
      ((Fintype.card Component : ℝ)*grazingInverseSquareMass)*(1/8)*(costs.lowPointwise 0)^2))
    pairedFlight S T i r ∧
    (∀ side t, t ∈ bumpDates u (date side) →
      let a := grazingEnergySynthesis (E side) (T.K i) ((E side).coefficients t)
      normAmp a ≤ J*B*(A*U) ∧ normAmp (a - energyFlight F z 0 t f) ≤
        (1+J*B)*(Q+(A*I+Real.sqrt (Fintype.card Component)*(A*R*D)))) ∧
    (∀ side t, t ∈ bumpDates u (date side) →
      (T.arms i r).cut t = (E side).cut ∧
      PilotSettings.linearCut (E side).frame ((E side).coefficients t) (C*(T.arms i r).P)
        (E side).cut ((E side).cut*(T.arms i r).generator t*(E side).cut) ∧
      (E side).cut = pilotFrameNumberCut (E side).frame (C*(T.arms i r).P) ∧
      ∀ n a, (E side).cut ((E side).frame.V n a) =
        if (∑ j, (n j : ℝ)) ≤ C*(T.arms i r).P then (E side).frame.V n a else 0) := by
  obtain ⟨_,dates,matched,_⟩ := pilotGrazing_registeredPoweredFlight T i r hF hD hLabel site hf cap coeff
  have hLow : ∀ side a k, ‖k‖ < (1/8:ℝ)*T.K i → ∀ j,
      (T.K i * Real.sqrt (T.K i)) * ‖grazingTensorFourier (E side) a k j‖ ≤
        costs.lowPointwise 0 * grazingSlotNorm a := by
    intro side a k hk j
    simpa only [pow_zero,div_one] using ((banks side).frequency_orders 0).2.2.2.1 a k hk j
  obtain ⟨flight,energy,cut⟩ := grazingPairedPoweredBanks_of_forced_packet F S W hδ hStrip hL
    costs.high_nonneg costs.infrared_nonneg (by norm_num : (0:ℝ) < 1/8) hR i r site dates
    (fun side => (banks side).high) (fun side => (banks side).infrared) hLow orbit hf hU cap
    coeff matched hv hForce hc hd initial forcing approx
  dsimp only at energy ⊢
  refine ⟨flight,fun side t ht => ?_,fun side t ht => ?_⟩
  · simpa only [grazingSynthesis_energy] using energy side t ht
  · obtain ⟨hCut,hLinear,hNumber⟩ := cut side t ht
    exact ⟨hCut,hLinear,(banks side).spectral_cut,hNumber⟩

end QG.Scalar.Measurements.Stations
