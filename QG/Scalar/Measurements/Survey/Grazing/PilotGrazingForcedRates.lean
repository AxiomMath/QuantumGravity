import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredAmplitude
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

/-! Energy and physical amplitude rates for both powered grazing dates. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Labels QG.Canonical Set
open Canonical.Stations Canonical.StationSources Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingAmbient
open ScalarModel.Stations (Record)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingSynthesis_energy from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier

set_option autoImplicit false
set_option maxHeartbeats 2600000

section ShortEnergy

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {L C : ℝ} {N : ℕ}
  {F : EinsteinFlow c} {S : History → Tangent}
  (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
  {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}

private theorem pilotGrazing_shortEnergy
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
    {t₀ : ℝ} (hFinish : T.finish < t₀) (hTime : t₀ ≤ D)
    {v force : ℝ → Amp} (hv : ∀ s, |s| < t₀ → SmoothEnergy (v s))
    (hForce : ∀ s, |s| < t₀ → SmoothEnergy (force s))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ force) (Ioo (-t₀) t₀))
    (hd : let z := energyData c (seedLabel c χ (T.predict i r).val)
      ∀ s, |s| < t₀ → ∀ m, HasDerivAt (coordinates m ∘ v)
        (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
          coordinates m (force s)) s)
    (initial : normAmp (v 0 - f) ≤ I)
    (forcing : ∀ s, |s| < t₀ → normAmp (force s) ≤ R)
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
        (1+J*B)*(Q+(A*I+Real.sqrt (Fintype.card Component)*(A*R*D)))) := by
  intro z J₀ B₀
  obtain ⟨_, _, matched, _⟩ := pilotGrazing_registeredPoweredFlight T i r hF hD hLabel site hf cap coeff
  have hDates (side : Bool) (t : ℝ) (ht : t ∈ bumpDates u (date side)) : |t| < t₀ := by
    obtain ⟨hStart, hStop⟩ := ((grazingWindow_data T i r site).1 side).2.1 ht
    have hNonneg : 0 ≤ t := T.limits.1.trans ((T.limits.2.2 i r).1.trans hStart)
    rw [abs_of_nonneg hNonneg]
    exact (hStop.trans (T.limits.2.2 i r).2.1).trans_lt hFinish
  have hStripShort : 4*t₀ < F.time/δ :=
    (mul_le_mul_of_nonneg_left hTime (by norm_num)).trans_lt hStrip
  have hLow : ∀ side a k, ‖k‖ < (1/8:ℝ)*T.K i → ∀ j,
      (T.K i * Real.sqrt (T.K i)) * ‖grazingTensorFourier (E side) a k j‖ ≤
        costs.lowPointwise 0 * grazingSlotNorm a := by
    intro side a k hk j
    simpa only [pow_zero, div_one] using ((banks side).frequency_orders 0).2.2.2.1 a k hk j
  obtain ⟨flight, energy, _⟩ := grazingPairedPoweredBanks_of_forced_packet F S W hδ hStripShort hL
    costs.high_nonneg costs.infrared_nonneg (by norm_num : (0:ℝ) < 1/8) hR i r site hDates
    (fun side => (banks side).high) (fun side => (banks side).infrared) hLow
    ⟨orbit.1, orbit.2.1, fun s hs => orbit.2.2 s (hs.trans hTime)⟩ hf hU cap
    coeff matched hv hForce hc hd initial forcing approx
  have hAR : 0 ≤ A*R := mul_nonneg (zero_le_one.trans W.bound) hR
  have hHigh := costs.high_nonneg
  have hWiden :
      (1 + J₀*B₀)*(Q+(A*I+Real.sqrt (Fintype.card Component)*(A*R*t₀))) ≤
      (1 + J₀*B₀)*(Q+(A*I+Real.sqrt (Fintype.card Component)*(A*R*D))) := by
    gcongr
  refine ⟨flight, fun side t ht => ?_⟩
  obtain ⟨hValue, hError⟩ := energy side t ht
  exact ⟨by simpa only [grazingSynthesis_energy] using hValue,
    by simpa only [grazingSynthesis_energy] using hError.trans hWiden⟩

end ShortEnergy

/-- The common forced-packet estimate supplies the two energy bounds and
an amplitude rate on the literal registered axes with a shorter forcing strip. -/
theorem pilotGrazing_forcedRates_short {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {F : EinsteinFlow c} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) {d A D M : ℝ}
    (W : F.TangentWindow d A) (hD : 0 < D) (hM : 0 < M) (costs : PilotGrazingInstalledCosts) :
    ∃ B ≥ (1:ℝ), ∀ {w : Field x} {χ : Test} {H : Harmonics} {b : ℝ} {P : Prior e χ b H}
      {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
      {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
      {δ : ℝ}, δ ∈ Ioc 0 d → 4*D < F.time/δ → P.time ≤ D → 0 < L → 0 < N → 1 ≤ T.K i →
    P.z (T.predict i r).val = seedLabel c χ (T.predict i r).val →
    T.sites i r = .grazing y p u date E →
    ∀ {dilation width : ℝ} {rawBand : Annulus} {ι : Bool → Type} {G : ∀ side, ι side → TT},
    (∀ side, PilotGrazingInstalledBank costs N C L (T.K i) dilation
      (C*(T.arms i r).P) width T.localizationError (y (date side)) (p (date side))
      rawBand (T.bands i) (G side) (E side)) →
    let z := energyData c (seedLabel c χ (T.predict i r).val)
    SmoothEnergy z → xNorm 6 z ≤ δ → (∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ) →
    ∀ {f : Amp}, AmpCore c f → normAmp f ≤ M*pilotDecay N (-(9/8)) → normAmp (toAmp c f) ≤ C →
    Amplitude (toAmp c (toAmp c f)) → normAmp (toAmp c (toAmp c f)) ≤ M*pilotDecay N (-(9/8)) →
    (∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = pilotGrazingFlightCoefficients S (T.predict i r) (E side) (T.K i) f t) →
    ∀ {t₀ : ℝ}, T.finish < t₀ → t₀ ≤ D →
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
    ∀ side t, t ∈ bumpDates u (date side) →
      let a := grazingEnergySynthesis (E side) (T.K i) ((E side).coefficients t)
      normAmp a ≤ B*pilotDecay N (-(9/8)) ∧
      normAmp (a - energyFlight F z 0 t f) ≤ B*pilotDecay N 6 ∧
      normAmp ((T.arms i r).axis t - (S [(P.z (T.predict i r).val,t)]).direct (toAmp c f)) ≤
        B*pilotDecay N 2 := by
  obtain ⟨H₀,hH₀,physical⟩ := pilotGrazing_registeredAmplitude hF
  have hA : 0 ≤ A := zero_le_one.trans W.bound
  have hPlanck := c.quantum
  let J := 2*‖(Real.sqrt 2 : ℂ)⁻¹‖*Real.sqrt c.hbar*(costs.high+1)
  let Q := 2*‖fieldScale c.hbar‖*(1 + Real.sqrt (((1/8:ℝ)⁻¹)^2 +
    ((Fintype.card Component : ℝ)*grazingInverseSquareMass)*(1/8)*(costs.lowPointwise 0)^2))
  let energyValue := J * Q * (A * M)
  let energyError := (1 + J * Q) * (M + (A * M + Real.sqrt (Fintype.card Component) * (A * M * D)))
  let amplitudeFactor := Q^2 * (A * M) + M +
    c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * (H₀ * (A * M)) * D)
  let amplitudeCost := Real.sqrt (energyError * amplitudeFactor)
  let B := max 1 (max energyValue (max energyError amplitudeCost))
  have hEnergyError : 0 ≤ energyError := by dsimp [energyError,J,Q]; positivity [costs.high_nonneg]
  have hAmplitudeFactor : 0 ≤ amplitudeFactor := by dsimp [amplitudeFactor]; positivity
  have hValueB : energyValue ≤ B :=
    (le_max_left energyValue _).trans (le_max_right 1 _)
  have hErrorB : energyError ≤ B :=
    ((le_max_left energyError amplitudeCost).trans (le_max_right energyValue _)).trans (le_max_right 1 _)
  have hAmplitudeB : amplitudeCost ≤ B :=
    ((le_max_right energyError amplitudeCost).trans (le_max_right energyValue _)).trans (le_max_right 1 _)
  refine ⟨B,le_max_left 1 _,?_⟩
  intro w χ H b P N L C T i r y p u date E δ hδ hStrip hPrior hL hN hK hLabel site
    dilation width rawBand ι G banks z hz hzSize hzFlow f hf hFNorm cap hfDouble hDoubleNorm coeff
    t₀ hFinish hTime v force hv hForce hCont hDer initial forcing approx
  have hInputRate := (pilotDecay_pos hN (-(9/8))).le
  have hErrorRate := (pilotDecay_pos hN 6).le
  have hOutputRate := (pilotDecay_pos hN 2).le
  obtain ⟨flight,energies⟩ := pilotGrazing_shortEnergy T i r
    hF W hδ hStrip hPrior hL (mul_nonneg hM.le hErrorRate) hLabel site banks
    ⟨hz,hzSize,hzFlow⟩ hf hFNorm cap coeff hFinish hTime hv hForce hCont hDer initial forcing approx
  obtain ⟨_,dates,_,_⟩ := pilotGrazing_registeredPoweredFlight T i r hF hPrior hLabel site hf cap coeff
  refine ⟨flight,?_⟩
  intro side t ht a
  let residual := (T.arms i r).axis t - (S [(P.z (T.predict i r).val,t)]).direct (toAmp c f)
  obtain ⟨hValue,hError⟩ := energies side t ht
  have hValue' : normAmp a ≤ energyValue * pilotDecay N (-(9/8)) := by
    refine hValue.trans_eq ?_
    change J * Q * (A * (M * pilotDecay N (-(9/8)))) = _
    dsimp only [energyValue]
    ring
  have hError' : normAmp (a - energyFlight F z 0 t f) ≤ energyError * pilotDecay N 6 := by
    refine hError.trans_eq ?_
    change (1 + J * Q) * (M * pilotDecay N 6 +
      (A * (M * pilotDecay N 6) + Real.sqrt (Fintype.card Component) * (A * (M * pilotDecay N 6) * D))) = _
    dsimp only [energyError]
    ring
  have hPhysical := physical T i r W hδ hStrip hPrior hL hLabel site banks
    hz hzSize hzFlow hf hFNorm cap hfDouble coeff side t ht
  change normAmp residual ^ 2 ≤ normAmp (a - energyFlight F z 0 t f) *
    (Q^2 / T.K i * (A * (M * pilotDecay N (-(9/8)))) + normAmp (toAmp c (toAmp c f)) +
      c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * (H₀ * (A * (M * pilotDecay N (-(9/8))))) * |t|))
    at hPhysical
  have hCarrier : Q^2 / T.K i ≤ Q^2 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hK)).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hK (sq_nonneg Q)
  have hFactor : Q^2 / T.K i * (A * (M * pilotDecay N (-(9/8)))) +
      normAmp (toAmp c (toAmp c f)) +
        c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * (H₀ * (A * (M * pilotDecay N (-(9/8))))) * |t|) ≤
      amplitudeFactor * pilotDecay N (-(9/8)) := by
    calc
      _ ≤ Q^2 * (A * (M * pilotDecay N (-(9/8)))) + M * pilotDecay N (-(9/8)) +
          c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * (H₀ * (A * (M * pilotDecay N (-(9/8))))) * D) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hCarrier (by positivity)) hDoubleNorm)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dates side t ht).le (by positivity))
            (inv_nonneg.mpr hPlanck.le))
      _ = _ := by dsimp only [amplitudeFactor]; ring
  have hExponent : pilotDecay N 6 * pilotDecay N (-(9/8)) ≤ (pilotDecay N 2)^2 := by
    rw [pilotDecay_mul hN, pilotDecay_pow]
    exact pilotDecay_antitone hN (by norm_num)
  have hSquare : normAmp residual ^ 2 ≤ (B * pilotDecay N 2)^2 := by
    calc
      _ ≤ normAmp (a - energyFlight F z 0 t f) * (amplitudeFactor * pilotDecay N (-(9/8))) :=
        hPhysical.trans (mul_le_mul_of_nonneg_left hFactor (Real.sqrt_nonneg _))
      _ ≤ (energyError * amplitudeFactor) * (pilotDecay N 6 * pilotDecay N (-(9/8))) :=
        (mul_le_mul_of_nonneg_right hError' (mul_nonneg hAmplitudeFactor hInputRate)).trans_eq (by ring)
      _ ≤ (energyError * amplitudeFactor) * (pilotDecay N 2)^2 :=
        mul_le_mul_of_nonneg_left hExponent (mul_nonneg hEnergyError hAmplitudeFactor)
      _ = (amplitudeCost * pilotDecay N 2)^2 := by
        rw [mul_pow, show amplitudeCost^2 = energyError * amplitudeFactor from
          Real.sq_sqrt (mul_nonneg hEnergyError hAmplitudeFactor)]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hOutputRate)
        (mul_le_mul_of_nonneg_right hAmplitudeB hOutputRate) 2
  exact ⟨hValue'.trans (mul_le_mul_of_nonneg_right hValueB hInputRate),
    hError'.trans (mul_le_mul_of_nonneg_right hErrorB hErrorRate),
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) hOutputRate) hSquare⟩

/-- The full-strip version uses the containing comparison interval for the forcing data. -/
theorem pilotGrazing_forcedRates {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {F : EinsteinFlow c} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) {d A D M : ℝ}
    (W : F.TangentWindow d A) (hD : 0 < D) (hM : 0 < M) (costs : PilotGrazingInstalledCosts) :
    ∃ B ≥ (1:ℝ), ∀ {w : Field x} {χ : Test} {H : Harmonics} {b : ℝ} {P : Prior e χ b H}
      {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
      {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
      {δ : ℝ}, δ ∈ Ioc 0 d → 4*D < F.time/δ → P.time ≤ D → 0 < L → 0 < N → 1 ≤ T.K i →
    P.z (T.predict i r).val = seedLabel c χ (T.predict i r).val →
    T.sites i r = .grazing y p u date E →
    ∀ {dilation width : ℝ} {rawBand : Annulus} {ι : Bool → Type} {G : ∀ side, ι side → TT},
    (∀ side, PilotGrazingInstalledBank costs N C L (T.K i) dilation
      (C*(T.arms i r).P) width T.localizationError (y (date side)) (p (date side))
      rawBand (T.bands i) (G side) (E side)) →
    let z := energyData c (seedLabel c χ (T.predict i r).val)
    SmoothEnergy z → xNorm 6 z ≤ δ → (∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ) →
    ∀ {f : Amp}, AmpCore c f → normAmp f ≤ M*pilotDecay N (-(9/8)) → normAmp (toAmp c f) ≤ C →
    Amplitude (toAmp c (toAmp c f)) → normAmp (toAmp c (toAmp c f)) ≤ M*pilotDecay N (-(9/8)) →
    (∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = pilotGrazingFlightCoefficients S (T.predict i r) (E side) (T.K i) f t) →
    ∀ {v force : ℝ → Amp}, (∀ s, |s| < D → SmoothEnergy (v s)) →
    (∀ s, |s| < D → SmoothEnergy (force s)) →
    (∀ m, ContinuousOn (coordinates m ∘ force) (Ioo (-D) D)) →
    (∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (force s)) s) →
    normAmp (v 0 - f) ≤ M*pilotDecay N 6 →
    (∀ s, |s| < D → normAmp (force s) ≤ M*pilotDecay N 6) →
    (∀ side t, t ∈ bumpDates u (date side) →
      ∃ a : Fin (E side).n → Bool → ℝ,
        normAmp (v t - grazingEnergySynthesis (E side) (T.K i) a) ≤ M*pilotDecay N 6) →
    pairedFlight S T i r ∧
    ∀ side t, t ∈ bumpDates u (date side) →
      let a := grazingEnergySynthesis (E side) (T.K i) ((E side).coefficients t)
      normAmp a ≤ B*pilotDecay N (-(9/8)) ∧
      normAmp (a - energyFlight F z 0 t f) ≤ B*pilotDecay N 6 ∧
      normAmp ((T.arms i r).axis t - (S [(P.z (T.predict i r).val,t)]).direct (toAmp c f)) ≤
        B*pilotDecay N 2 := by
  obtain ⟨B, hB, run⟩ := pilotGrazing_forcedRates_short hF W hD hM costs
  refine ⟨B, hB, ?_⟩
  intro w χ H b P N L C T i r y p u date E δ hδ hStrip hPrior hL hN hK hLabel site
    dilation width rawBand ι G banks z hz hzSize hzFlow f hf hFNorm cap hfDouble hDoubleNorm coeff
  exact run T i r hδ hStrip hPrior hL hN hK hLabel site banks hz hzSize hzFlow
    hf hFNorm cap hfDouble hDoubleNorm coeff (t₀ := D) (T.limits.2.1.trans_le hPrior) le_rfl

end QG.Scalar.Measurements.Stations
