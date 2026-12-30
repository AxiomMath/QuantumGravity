import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSkewControl
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOpenPhase
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior

/-! Chronological derivative of the literal grazing phase on the signed chart. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Boson
open QG.Canonical.BH.RegularFlow QG.Canonical.StationSources QG.Scalar.Geometry
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingSecantExtension
open QG.Scalar.Laboratory.PilotGrazingCenterDerivative
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.ScalarModel.Stations (Record)
open private grazingSynthesisLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open scoped Classical Topology ContDiff Interval

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1800000

/-- A uniform signed chart chooses the solved direction before the plan and
reduces the literal derivative to one chronological integral. -/
theorem pilotGrazingChronology {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
    (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
    ∀ {S : History → Tangent}, QG.Scalar.Integration.PilotBounds F e S →
    ∀ {H : Harmonics} {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    let seed := fun q => energyData c (seedLabel c χ q)
    ∃ O : Set Param, IsOpen O ∧ (↑P.box : Set Param) ⊆ O ∧ O ⊆ B.V ∧
    ∃ K ≥ (1:ℝ), ∀ a : Param, ‖a‖ = 1 →
    ∃ Y : SolvedDirection F seed O τ a, ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C)
      (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
      {E : Bool → BumpFrame w}, T.sites i r = .grazing y p u date E →
    ∀ {s₀ t₀ : ℝ}, (∀ side, bumpDates u (date side) ⊆ Icc s₀ t₀) →
      Icc s₀ t₀ ⊆ Icc 0 P.time → pairedFlight S T i r →
    ∀ {ε M U : ℝ}, 0 ≤ ε → 0 ≤ M → 0 ≤ U → ∀ f : Amp, SmoothEnergy f → normAmp f ≤ U →
    let β := (T.predict i r).val
    let z := seed β
    let Z (q : ℝ) := energyFlight F z 0 q f
    let Ω (q : ℝ) := 2 * (pairAmp (toAmp c (Z q))
      (toAmp c (vectorField (gradientRate F (F.flow z q) (Y.value (β,q)) (Z q))))).im
    let h := (T.arms i r).h
    (∀ side t, t ∈ bumpDates u (date side) →
      let v := energyData c (grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t))
      normAmp v ≤ M ∧ normAmp (v - Z t) ≤ ε) →
    ContinuousOn Ω (Icc s₀ t₀) ∧
    ‖fderiv ℝ (Canonical.Stations.phase S P (T.arms i r)) β a -
        (-(1/2 : ℝ) * ∫ q in Icc s₀ t₀, (wordPrimitive h q)^2 * Ω q)‖ ≤ K*ε*(M+U) := by
  obtain ⟨d, A, δ, cap, A₁, window, hδ, hWindowTime, hcap, _, chart⟩ :=
    pilotGrazingChart F hτ
  refine ⟨cap, hcap, ?_⟩
  intro x w e χ hχ b center B hSize S hF H C₀ V I hI P seed
  obtain ⟨O, hO, hCover, hInside, hPos, hKernel, hCoordinates, hFlight, B₀, hB₀,
    velocity, _, hRates⟩ := chart B hSize
  obtain ⟨_, _, transport⟩ := stationPrior_transport hF
  have hTime : P.time = τ/2 := rfl
  have hTimeLt : P.time < τ := hTime.symm ▸ half_lt_self hτ
  have hFlights (p : Param) (hp : p ∈ O) (s : ℝ) (hs : s ∈ Icc 0 P.time)
      (t : ℝ) (ht : t ∈ Icc 0 P.time) (v : Amp) (hv : SmoothEnergy v) :
      SmoothEnergy (energyFlight F (seed p) s t v) ∧
        normAmp (energyFlight F (seed p) s t v) ≤ A * normAmp v := by
    have h := hFlight p hp s hs t ht v hv
    exact ⟨h.1, h.2.1⟩
  have rates (a : Param) (ha : ‖a‖ = 1) :
      ∃ Y : SolvedDirection F seed O τ a, ∀ p ∈ O, ∀ t ∈ Icc 0 P.time, ∀ v,
        SmoothEnergy v →
          let g := gradientRate F (F.flow (seed p) t) (Y.value (p,t)) v
          SmoothEnergy g ∧ normAmp g ≤ B₀ * normAmp v := by
    obtain ⟨Y, _, _, _, hRate⟩ := hRates a a ha ha
    refine ⟨Y, fun p hp t ht v hv => ?_⟩
    have h := hRate p hp t ht v hv
    exact ⟨h.1, h.2.2.1⟩

  let cost := 4 * (c.hbar⁻¹ * B₀ * A^2) * (τ/2)
  let K := max 1 cost
  have hCost : cost ≤ K := le_max_right _ _
  refine ⟨O, hO, hCover, hInside, K, le_max_left _ _, ?_⟩
  intro a ha
  obtain ⟨Y, hRatesY⟩ := rates a ha
  refine ⟨Y, ?_⟩
  intro N L C T i r y p u date E site s₀ t₀ dates hSlab paired ε M U hε hM hU f hf hfU
    β z Z Ω h banks

  have hβ : β ∈ O := hCover (T.predict i r).property
  have datesInChart : Icc 0 P.time ⊆ Ioo (-τ) τ := fun t ht =>
    ⟨(neg_lt_zero.mpr hτ).trans_le ht.1, ht.2.trans_lt hTimeLt⟩
  have slab : Icc s₀ t₀ ⊆ Icc 0 P.time ∩ Ioo (-τ) τ :=
    fun _ ht => ⟨hSlab ht, datesInChart (hSlab ht)⟩
  have hPredicted := (transport (T.predict i r)).2
  obtain ⟨M₀, hM₀, M₁, hM₁, bounds⟩ :=
    pilotGrazingSkewControl F window hδ hτ hWindowTime hTimeLt hB₀ hM i r site
      hO hPos hKernel hCoordinates hFlights rates (fun side t ht => (banks side t ht).1)
  have hBank := seedFlightPhase_center_chronological F window hδ hτ hWindowTime
    hB₀ hε hM hU hM₀ hM₁ i r site dates slab paired hPredicted hO hPos hβ
    hKernel hCoordinates bounds Y hf hfU banks
    (fun q hq v hv => (hRatesY β hβ q (hSlab hq) v hv).2)

  let Λ (q : ℝ) := testedRate F (F.flow z q) (Y.value (β,q)) (Z q) (Z q)
  have hZero : |(0:ℝ)| ≤ τ := by simpa only [abs_zero] using hτ.le
  have hΛ : ContinuousOn Λ (Icc s₀ t₀) :=
    (registered_testedRate_continuousOn F window hδ hWindowTime hZero hZero hβ
      hKernel hCoordinates Y hf hf).mono (fun _ hq => (slab hq).2)
  have hΩ : ContinuousOn Ω (Icc s₀ t₀) := by
    have hTwo : ContinuousOn (fun q => 2 * Λ q) (Icc s₀ t₀) := continuousOn_const.mul hΛ
    have hEq : (fun q => 2 * Λ q) = Ω := by
      funext q
      rw [show Λ q = (1/2 : ℝ) * Ω q from testedRate_eq_half_symplectic F _ _ _ _]
      ring
    rwa [hEq] at hTwo
  obtain ⟨_, agree⟩ :=
    B.pilot_grazingOpenPhase hτ V hI hF window hδ hWindowTime hO hInside hKernel T i r site
  refine ⟨hΩ, ?_⟩
  rw [← (agree β hβ).1.fderiv_eq]
  refine hBank.trans ?_
  calc
    _ = cost * ε * (M+U) := by rw [hTime]; dsimp only [cost]; ring
    _ ≤ K * ε * (M+U) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCost hε) (add_nonneg hM hU)

end QG.Scalar.Measurements.Stations
