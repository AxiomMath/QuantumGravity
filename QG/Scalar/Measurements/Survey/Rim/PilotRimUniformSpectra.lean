import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralSchedule

/-! A rapid localization error uniform over the stationary carriers and bands. -/

noncomputable section
open Filter Set Metric QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open ScalarModel.Stations (frequency)
open private angularTail_mono from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The two unreturned quadratures at the prescribed stationary scale,
uniformly over every admissible center, carrier direction and registered band. -/
def PilotRimSpectraAt (c : Constants) (χ : ContDiffBump (0 : Space3)) (κ : Fin 6 → ℝ)
    (lo hi ρ d D : ℝ) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ {C separation M : ℝ}
    (R : PilotChosenBands N C d D separation (fun i => κ i * frequency N i) M)
    (i : Fin 6), i.val < 2 →
    let K := κ i * frequency N i
    let r := ρ/(N:ℝ)
    ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
    (hr : 0 < r) →
    (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
    let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
    frequencyTail ε (pairedCarriers p (K/4)) (pilotChosenRimAxis c i K f) ∧
    angularTail modes ε (R.bands i) (pilotChosenRimAxis c i K f)

theorem eventually_pilotRim_rapidSpectra (c : Constants) (χ : ContDiffBump (0 : Space3))
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i) {lo hi ρ d D : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hρ : 0 < ρ) (hd : d < lo/2) (hD : 2*hi < D) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, PilotRimSpectraAt c χ κ lo hi ρ d D N (ε N) := by
  refine pilotRim_choose_rapid_bound (PilotRimSpectraAt c χ κ lo hi ρ d D) ?_ ?_
  · intro N X Y h hXY C separation M R i hi K r y p hy hHi hp hTan hr hAnn f
    obtain ⟨hFreq,hAng⟩ := h R i hi y p hy hHi hp hTan hr hAnn
    exact ⟨⟨hFreq.1,hFreq.2.trans hXY⟩,angularTail_mono hAng hXY⟩
  · intro m
    obtain ⟨E,hE,h⟩ := eventually_pilotRim_registeredSpectra c χ κ hκ hlo hhi hρ hd hD m
    refine ⟨E,hE,?_⟩
    filter_upwards [h] with N hN
    intro C separation M R i hi K r y p hy hHi hp hTan hr hAnn f
    exact (hN R i hi y p hy hHi hp hTan hr hAnn).2

end QG.Scalar.Measurements.Stations
