import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingAmplitudeResidual
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledInverse
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPoweredBanks
import QG.Scalar.Measurements.Survey.Rim.StationHessian

/-! Physical amplitude residual on both powered dates of a registered arm. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Labels QG.Canonical
open Canonical.Stations Canonical.StationSources Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingFlightInsertions Set
open ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private toAmp_congr from QG.Scalar.Geometry.Flow.RayAmplitude
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds
open private grazingEnergyFlight_zero coordinates_congr_ordinary
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The actual registered axis inherits the physical residual estimate
from the common tangent flight and the installed inverse synthesis. -/
theorem pilotGrazing_registeredAmplitude {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {F : EinsteinFlow c} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ H₀ > (0:ℝ), ∀ {w : Field x} {χ : Test} {H : Harmonics} {b : ℝ} {P : Prior e χ b H}
      {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
      {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
      {d A δ D U : ℝ} (_W : F.TangentWindow d A), δ ∈ Ioc 0 d → 4*D < F.time/δ →
    P.time ≤ D → 0 < L →
    P.z (T.predict i r).val = seedLabel c χ (T.predict i r).val →
    T.sites i r = .grazing y p u date E →
    ∀ {costs : PilotGrazingInstalledCosts} {dilation width : ℝ} {rawBand : Annulus}
      {ι : Bool → Type} {G : ∀ side, ι side → TT},
    (∀ side, PilotGrazingInstalledBank costs N C L (T.K i) dilation
      (C*(T.arms i r).P) width T.localizationError (y (date side)) (p (date side))
      rawBand (T.bands i) (G side) (E side)) →
    let z := energyData c (seedLabel c χ (T.predict i r).val)
    SmoothEnergy z → xNorm 6 z ≤ δ → (∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ) →
    ∀ {f : Amp}, AmpCore c f → normAmp f ≤ U → normAmp (toAmp c f) ≤ C →
    Amplitude (toAmp c (toAmp c f)) →
    (∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = pilotGrazingFlightCoefficients S (T.predict i r) (E side) (T.K i) f t) →
    let B := 2*‖fieldScale c.hbar‖*(1 + Real.sqrt (((1/8:ℝ)⁻¹)^2 +
      ((Fintype.card Component : ℝ)*grazingInverseSquareMass)*(1/8)*(costs.lowPointwise 0)^2))
    ∀ side t, t ∈ bumpDates u (date side) →
      let a := grazingEnergySynthesis (E side) (T.K i) ((E side).coefficients t)
      normAmp ((T.arms i r).axis t - (S [(P.z (T.predict i r).val,t)]).direct (toAmp c f)) ^ 2 ≤
        normAmp (a - energyFlight F z 0 t f) *
          (B^2 / T.K i * (A*U) + normAmp (toAmp c (toAmp c f)) +
            c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * (H₀*(A*U)) * |t|)) := by
  obtain ⟨r₀,hr,_,hSmall,hessianBound⟩ := hF.hessian
  obtain ⟨H₀,hH₀,hessian⟩ := hessianBound r₀ hr.le
  have hGrowth : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  have hCap : F.growth * e.small ≤ r₀ / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * F.growth by positivity)).mp hSmall
    linarith
  refine ⟨H₀,hH₀,?_⟩
  intro w χ H b P N L C T i r y p u date E d A δ D U W hδ hStrip hD hL
    hLabel site costs dilation width rawBand ι G banks z hz hzSize hzFlow f hf hU cap hDouble coeff B
  let v (s : ℝ) := F.tangent z f s
  let g (s : ℝ) := F.gradient.linearization (F.flow z s) (v s)
  have hWindow := W.interval hδ hz hzSize
  have hTime (s : ℝ) (hs : s ∈ Icc 0 P.time) : |s| ≤ F.time / δ := by
    rw [abs_of_nonneg hs.1]
    linarith [hs.2, hs.1]
  have hEquation (s : ℝ) (hs : s ∈ Icc 0 P.time) :=
    hWindow.equation f hf.1 s (hTime s hs)
  have hNorm (s : ℝ) (hs : s ∈ Icc 0 P.time) : normAmp (v s) ≤ A * U :=
    (hWindow.bound f hf.1 s (hTime s hs)).trans
      (mul_le_mul_of_nonneg_left hU (zero_le_one.trans W.bound))
  have hReg := stationPrior_regular (T.predict i r)
  obtain ⟨_,δreg,hδreg,hSize,_⟩ := Fields.regular_restart e hReg (i := 0) (by simp)
  simp only [Canonical.restart,List.take_zero,Canonical.follow,List.foldl_nil,
    List.getElem?_cons_zero,Option.getD_some,zero_add] at hSize
  have hVelocity (s : ℝ) (hs : s ∈ Icc 0 P.time) :
      X 2 (g s) ∧ normAmp (g s) ≤ H₀ * (A * U) := by
    obtain ⟨hyS,h₆⟩ :=
      stationPrior_growth hF hReg hs (hδreg.1.trans_le hδreg.2) (hSize.trans hδreg.2)
    rw [hLabel] at hyS h₆
    let Y := F.flow z s
    have hy₆ : xNorm 6 Y ≤ r₀ / 2 := h₆.trans hCap
    have hy : inBall r₀ Y := ⟨hyS 2,
      ((lower_X (show 2 ≤ 6 by decide) (hyS 6)).2.trans hy₆).trans_lt (half_lt_self hr)⟩
    have hy₃ : xNorm 3 Y ≤ r₀ :=
      ((lower_X (show 3 ≤ 6 by decide) (hyS 6)).2.trans hy₆).trans (half_le_self hr.le)
    have hg := (hessian hy hyS hy₃ (hEquation s hs).1).1
    exact ⟨F.gradient.linearization_X _ _, hg.trans (mul_le_mul_of_nonneg_left (hNorm s hs) hH₀.le)⟩
  have hK := grazingCarrier_positive site
  have hEndpoint := (grazingWindow_data T i r site).1
  obtain ⟨_,dates,matched,_⟩ := pilotGrazing_registeredPoweredFlight T i r hF hD hLabel site hf cap coeff
  intro side t ht a
  obtain ⟨hStart,hStop⟩ := (hEndpoint side).2.1 ht
  have hPrior : t ∈ Icc 0 P.time :=
    ⟨T.limits.1.trans ((T.limits.2.2 i r).1.trans hStart),
      hStop.trans ((T.limits.2.2 i r).2.1.trans T.limits.2.1.le)⟩
  have hZero : (0:ℝ) ∈ Icc 0 P.time := ⟨le_rfl,P.future.1.le⟩
  have hMatch : (S [(P.z (T.predict i r).val,t)]).direct (toAmp c f) =ᵐ[volume] toAmp c (v t) :=
    matched side t ht
  have hCoefficient : (E side).coefficients t =
      PilotSettings.coordinates ((E side).q (T.K i)) ((E side).p (T.K i)) (toAmp c (v t)) :=
    (coeff side t ht).trans (coordinates_congr_ordinary _ _ hMatch)
  have hV : Amplitude (v t) := by
    simpa only [X,xWeight_zero_eq] using (hEquation t hPrior).1 0
  have hVPhysical : Amplitude (toAmp c (v t)) :=
    amplitude_congr hMatch (mapValid (S [(P.z (T.predict i r).val,t)]).continuous.1 hf.2)
  obtain ⟨hFirst,hSecond,hInverse,hSynthesis⟩ :=
    (banks side).inverse_momentum hL hK hV
  rw [← hCoefficient] at hFirst hSecond hInverse hSynthesis
  have ha : X 0 a := grazingEnergySynthesis_smooth (E side) (T.K i) ((E side).coefficients t) 0
  have hInitial := toAmp_congr c (toAmp_congr c (hWindow.initial f hf.1))
  have hFlight : v t =ᵐ[volume] energyFlight F z 0 t f :=
    grazingEnergyFlight_zero F W hδ hStrip hz hzSize hzFlow (dates side t ht).le hf.1
  have hResidual := pilotGrazingAmplitude_residual (f := v) (g := g)
    (fun s hs => (hEquation s hs).1 0) hVelocity
    (fun s hs => ((hEquation s hs).2 0).hasDerivWithinAt) t 0 hPrior hZero hVPhysical
    (amplitude_congr hInitial.symm hDouble) ha hFirst hSecond
  have hResidualFlight : a - v t =ᵐ[volume] a - energyFlight F z 0 t f :=
    (EventuallyEq.rfl : a =ᵐ[volume] a).sub hFlight
  rw [normAmp_congr hInitial, sub_zero, normAmp_congr hResidualFlight] at hResidual
  obtain ⟨_,_,_,_,_,hLaw,_,_⟩ := hEndpoint side
  have hAxis : toAmp c a =ᵐ[volume] (T.arms i r).axis t :=
    hSynthesis.trans (EventuallyEq.of_eq (hLaw t ht).2.2.1.symm)
  rw [← normAmp_congr (hAxis.sub hMatch.symm)]
  have hInverse' : normAmp (toAmp c (toAmp c a)) ≤ B^2 / T.K i * (A * U) :=
    hInverse.trans (mul_le_mul_of_nonneg_left (hNorm t hPrior) (div_nonneg (sq_nonneg B) hK.le))
  exact hResidual.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hInverse' le_rfl) le_rfl) (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Stations
