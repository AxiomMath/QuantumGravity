import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingChart
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOpenPhase
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Measurements.Survey.Apparatus.PilotCoefficientAnalysis
import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm

/-! First and second derivatives of the installed grazing phase on one open neighborhood. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Boson QG.Boson.Labels
open QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission QG.Canonical.StationSources
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingSecantExtension
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Geometry.DifferenceProof (amplitudeReal mapValid)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingSynthesisLabel grazingSynthesis_amplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open scoped Classical Topology

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 2000000

/-- The ambient signed chart bounds the literal grazing phase, uniformly in the plan. -/
theorem pilotGrazingHessianOpen {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
    (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
    ∀ {S : History → Tangent}, QG.Scalar.Integration.PilotBounds F e S →
    ∀ {H : Harmonics} {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ (W : PilotGrazingInstalledCosts) {R : ℝ}, 0 ≤ R →
    ∃ O : Set Param, IsOpen O ∧ (↑P.box : Set Param) ⊆ O ∧ ∃ M ≥ (1:ℝ), ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C), 0 < L → R ≤ C →
    ∀ (i : Fin 6) (r : Record), 1 ≤ T.K i →
    ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
    T.sites i r = .grazing y p u date E →
    (∀ side, GrazingTensorHigh (E side) (T.K i) W.high ∧
      GrazingTensorInfrared (E side) (T.K i) W.infrared) →
    ∀ f : Amp, Amplitude f → normAmp f ≤ R →
    (∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = Canonical.PilotSettings.coordinates
        ((E side).q (T.K i)) ((E side).p (T.K i))
        ((S [(P.z (T.predict i r).val,t)]).direct f)) →
    let g := Canonical.Stations.phase S P (T.arms i r)
    ∀ β ∈ O, DifferentiableAt ℝ g β ∧ DifferentiableAt ℝ (fderiv ℝ g) β ∧
      ‖fderiv ℝ g β‖ ≤ M*T.K i ∧ ‖fderiv ℝ (fderiv ℝ g) β‖ ≤ M*(T.K i)^2 := by
  obtain ⟨d, A, δ, cap, A₁, window, hδ, hWindowTime, hcap, hA₁, chart⟩ :=
    pilotGrazingChart F hτ
  refine ⟨cap, hcap, ?_⟩
  intro x w e χ hχ b center B hSize S hF H C₀ V I hI P W R hR
  obtain ⟨O, hO, hCover, hInside, hPos, hKernel, hCoordinates, hFlight, B₀, hB₀,
    velocity, hVelocity, hRates⟩ := chart B hSize
  obtain ⟨transportBound, hTransportBound, transport⟩ := stationPrior_transport hF

  let synthesisBound :=
    (2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar) * (Real.sqrt W.high + W.infrared)
  let coefficientBound := synthesisBound * (transportBound * R)
  let momentScale := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
  let E₀ := momentScale * (W.high + 1) * coefficientBound
  let E₁ := momentScale * (W.high^2 + W.high) * coefficientBound
  let axisBound := synthesisBound * coefficientBound
  let flightScale := Real.sqrt (Fintype.card Component) * (A * velocity * A₁ * (τ/2))
  let firstBound := 4 * (c.hbar⁻¹ * (B₀ * A * E₀ * (A * E₀)) * (τ/2))
  let secondBound := 4 * (c.hbar⁻¹ * ((2 * B₀ * A * E₀) * (A * E₀) * 1 +
    ((B₀ * A * E₀) * (flightScale * E₁) + (B₀ * flightScale * E₁) * (A * E₀))) * (τ/2))
  let M := max 1 (max firstBound secondBound)
  have hHigh := W.high_nonneg
  have hInfrared := W.infrared_nonneg
  have hTransportNonneg := zero_le_one.trans hTransportBound
  have hSynthesis : 0 ≤ synthesisBound := by dsimp [synthesisBound]; positivity
  have hCoefficients : 0 ≤ coefficientBound := by dsimp [coefficientBound]; positivity
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀, momentScale]; positivity
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁, momentScale]; positivity
  have hFirst : firstBound ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hSecond : secondBound ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨O, hO, hCover, M, le_max_left _ _, ?_⟩

  intro N L C T hL hRC i r hK y p u date E site bounds f hf hfR hMatch g β hβ
  have hKpos : 0 < T.K i := zero_lt_one.trans_le hK
  have hCarrier : T.K i ≤ (1 : ℝ) * (T.K i)^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hK hKpos.le
  have hTime : P.time = τ/2 := rfl
  have hDates := (pilotGrazing_poweredDates site).2
  have hDatesOpen (side : Bool) : bumpDates u (date side) ⊆ Ioo (-τ) τ := by
    intro t ht
    obtain ⟨ht₀, htP⟩ := hDates side ht
    exact ⟨(neg_lt_zero.mpr hτ).trans ht₀, htP.trans (hTime.symm ▸ half_lt_self hτ)⟩
  have hPaired := literalGrazing_pairedFlight S T i r site f hf (hfR.trans hRC) hMatch
  obtain ⟨hDirect, hPredicted⟩ := transport (T.predict i r)
  have synthesisLe (side : Bool) (v : Fin (E side).n → Bool → ℝ) :
      normAmp (PilotSettings.synthesis ((E side).q (T.K i)) ((E side).p (T.K i)) v) ≤
        synthesisBound * ‖grazingQuadratureVector v‖ := by
    have hAxes := ((grazingWindow_data T i r site).1 side).2.2.2.2.1
    exact (grazingSynthesis_of_tensorBounds (E side) hL hKpos hHigh hInfrared
      hAxes (bounds side).1 (bounds side).2 v).1
  have moments (side : Bool) (t : ℝ) (ht : t ∈ bumpDates u (date side)) :
      let z := grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t)
      normAmp (energyData c z) ≤ E₀ * Real.sqrt (T.K i) ∧
      xNorm 1 (energyData c z) ≤ E₁ * (T.K i * Real.sqrt (T.K i)) ∧
      normAmp ((T.arms i r).axis t) ≤ axisBound := by
    let U := S [(P.z (T.predict i r).val,t)]
    have hDate := Ioo_subset_Icc_self (hDates side ht)
    have hq (j : Fin (E side).n) : Amplitude ((E side).q (T.K i) j) :=
      amplitudeReal _ (amplitude_valid c.quantum _)
    have hp (j : Fin (E side).n) : Amplitude ((E side).p (T.K i) j) :=
      amplitudeReal _ (amplitude_valid c.quantum _)
    have hCoeff : ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ coefficientBound := by
      rw [hMatch side t ht]
      refine (pilotCoordinates_norm_le_of_synthesis _ _ hq hp hSynthesis (synthesisLe side)
        (mapValid U.continuous.1 hf)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hSynthesis
      exact ((hDirect t hDate).1.2 f hf).1.trans
        (mul_le_mul_of_nonneg_left hfR hTransportNonneg)
    have hMoments := grazing_endpoint_label_moments hL i r site side ht hHigh hInfrared
      (bounds side).1 (bounds side).2 hCoeff
    have hLabel := (grazing_endpoint_label i r site side ht).1
    refine ⟨hMoments.2.1, hMoments.2.2, ?_⟩
    rw [← hLabel, ← grazingSynthesis_amplitude]
    exact (synthesisLe side _).trans (mul_le_mul_of_nonneg_left hCoeff hSynthesis)

  have hPhase := seedFlightPhase_hessian_of_chart F window hδ hτ hWindowTime
    hTime.le hA₁ hB₀ hVelocity hE₀ hE₁ zero_le_one i r hCarrier site hPaired hDatesOpen moments
    hO hβ hPos hKernel hCoordinates hPredicted hFlight hRates
  obtain ⟨_, agree⟩ :=
    B.pilot_grazingOpenPhase hτ V hI hF window hδ hWindowTime hO hInside hKernel T i r site
  obtain ⟨hNear, hNearD, hHessianEq⟩ := agree β hβ
  refine ⟨hNear.differentiableAt_iff.mp hPhase.1,
    hNearD.differentiableAt_iff.mp hPhase.2.1, ?_, ?_⟩
  · rw [← hNear.fderiv_eq]
    refine hPhase.2.2.1.trans ?_
    calc
      _ = firstBound * T.K i := by dsimp only [firstBound]; ring
      _ ≤ M * T.K i := mul_le_mul_of_nonneg_right hFirst hKpos.le
  · rw [← hHessianEq]
    exact hPhase.2.2.2.trans (mul_le_mul_of_nonneg_right hSecond (sq_nonneg _))

end QG.Scalar.Measurements.Stations
