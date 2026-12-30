import QG.Scalar.Measurements.Survey.Rim.PilotChosenPlan

/-! Widening the localization tolerance of the literal pilot rows. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources PilotSettings
open ScalarModel.Stations (frequency)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
  {D : Design} {κ : Fin 6 → ℝ} {N : ℕ} {t₀ L C d d' separation M ε ε' : ℝ}
  {A : PilotChosenSchedule D κ N t₀ C}
  {B : PilotChosenBands N C d d' separation (fun i => κ i * frequency N i) M}
  {disk : Fin 5}

private theorem frequencyTail_mono {U : Set Space3} {a : Amp} (hle : ε ≤ ε')
    (h : frequencyTail ε U a) : frequencyTail ε' U a :=
  ⟨h.1, h.2.trans hle⟩

private theorem angularTail_mono {band : Annulus} {a : Amp} (hle : ε ≤ ε')
    (h : angularTail H ε band a) : angularTail H ε' band a := by
  obtain ⟨coeff, hApprox, hDifference, hError⟩ := h
  exact ⟨coeff, hApprox, hDifference, hError.trans hle⟩

/-- Widen both frequency and angular tails for the two slots of every endpoint tensor. -/
theorem endpointWindow_mono {K date : ℝ} {a : Arm w L} {prediction : P.box}
    {y p : ℝ → Space3} {u : ℝ → ℝ} {F : BumpFrame w} {band : Annulus} (hle : ε ≤ ε')
    (h : EndpointWindow P disk N C K ε a prediction y p u date F band) :
    EndpointWindow P disk N C K ε' a prediction y p u date F band := by
  unfold EndpointWindow at h ⊢
  obtain ⟨hDate, hDates, hCount, hSize, hFrame, hAxis, hCut, hTails⟩ := h
  refine ⟨hDate, hDates, hCount, hSize, hFrame, hAxis, hCut, fun j => ?_⟩
  obtain ⟨hSite, hFreqQ, hFreqP, hAngularQ, hAngularP, hFits⟩ := hTails j
  exact ⟨hSite, frequencyTail_mono hle hFreqQ, frequencyTail_mono hle hFreqP,
    angularTail_mono hle hAngularQ, angularTail_mono hle hAngularP, hFits⟩

/-- Widen the rim tails or the two grazing endpoints in a canonical window. -/
theorem window_mono {K : ℝ} {h₀ : ℝ → ℝ} {i : Fin 6} {a : Arm w L}
    {prediction : P.box} {launch : Space3 × Space3} {site : PilotSite w} {band : Annulus}
    (hle : ε ≤ ε') (h : Window P disk N C K ε h₀ D i a prediction launch site band) :
    Window P disk N C K ε' h₀ D i a prediction launch site band := by
  unfold Window at h ⊢
  obtain ⟨hLevel, hCarrierLow, hCarrierHigh, hBandLow, hBandHigh, hSite⟩ := h
  refine ⟨hLevel, hCarrierLow, hCarrierHigh, hBandLow, hBandHigh, ?_⟩
  cases site with
  | rim f y p =>
    obtain ⟨hi, hCut, hDurationLow, hDurationHigh, hPulse, hRimX, hGenerator,
      hNorm, hSupport, hInside, hDepth, hDirection, hCarrierNorm, hTangent, hAxis,
      hFreq, hAngular, hFits⟩ := hSite
    exact ⟨hi, hCut, hDurationLow, hDurationHigh, hPulse, hRimX, hGenerator,
      hNorm, hSupport, hInside, hDepth, hDirection, hCarrierNorm, hTangent, hAxis,
      frequencyTail_mono hle hFreq, angularTail_mono hle hAngular, hFits⟩
  | grazing y p u date E =>
    exact ⟨fun side => endpointWindow_mono hle (hSite.1 side), hSite.2⟩

/-- Widen the window proof of a chosen row while preserving its installed data. -/
def PilotChosenGridArm.widen {i : Fin 6} {u : P.box}
    (row : PilotChosenGridArm w L A B disk ε i u) {ε' : ℝ} (hle : ε ≤ ε') :
    PilotChosenGridArm w L A B disk ε' i u where
  arm := row.arm
  launch := row.launch
  site := row.site
  start_eq := row.start_eq
  stop_eq := row.stop_eq
  window := window_mono hle row.window
  sample_eq := row.sample_eq
  weights_eq := row.weights_eq
  rimOffset := row.rimOffset
  grazingSmooth := row.grazingSmooth
  grazingOffset := row.grazingOffset

theorem pilotChosenWiden_matches (S : History → Tangent) (rim : P.box)
    (rows : (i : Fin 6) → (u : ↥(pilotGrid N rim)) →
      PilotChosenGridArm w L A B disk ε i u.val) {ε' : ℝ} (hle : ε ≤ ε') :
    pilotChosenPrediction S rim (fun i u => (rows i u).widen hle) =
      pilotChosenPrediction S rim rows := rfl

end QG.Scalar.Measurements.Stations
