import QG.Scalar.Fields.Flight.Grazing.FlightFrameRecover
import QG.Scalar.Fields.Flight.Grazing.FlightFrameFrozen
import QG.Scalar.Fields.Flight.Grazing.FlightFramePriced
import QG.Scalar.Fields.Flight.Screen.FlightFrameVelocity

/-! On the carrier cap, recover the undifferentiated Hessian from
the energy equation for a single projected symbol. The scale beyond
which this works is uniform over all moving frames at the given prices. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws
open private amplitude_ordinaryPacket from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_action {c : Constants} (F : EinsteinFlow c) {J M : ℝ}
    (hJ : 1 ≤ J) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ {y : Amp}, inBall F.gradient.radius y → SmoothEnergy y →
    (∀ f, X 2 f → X 2 (F.gradient.linearization y f) ∧
      xNorm 2 (F.gradient.linearization y f) ≤ J * xNorm 2 f) →
    ∀ {lam q : ℝ} {u : Amp}, Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M →
    Amplitude u → normAmp u ≤ M → (∀ k, u k ≠ 0 → l^2/4 ≤ ‖k‖ ∧ ‖k‖ ≤ 3*l^2) →
    ∀ {B P : FrameOp} {m G : amplitudeSpace},
    ‖B‖ ≤ M → ‖P‖ ≤ M → ‖m‖ ≤ M → |q| ≤ M → ‖G - (l^2*q) • m‖ ≤ δ*l^2 →
    ∀ {e f : Amp}, ∀ he : Amplitude e, amplitudePoint he = P (-Complex.I • m) →
    normAmp (e - ordinaryPacket lam (-Complex.I • u)) ≤ δ → SmoothEnergy f →
    let H := F.gradient.linearization y
    let a := toEnergy c (ordinaryPacket lam u)
    let z := flightGrazingFrozen c (l^2) lam q 0 u
    normAmp (H a - H f) ≤ (η/4)*l →
    normAmp (flightFrameVelocity c l P B 1 m G - vectorField (H f)) ≤ M →
    X 2 a ∧ Amplitude z ∧ normAmp (H a - z) ≤ η*l := by
  let A := max M (4 * Real.sqrt c.hbar * M^2)
  have hMA : M ≤ A := le_max_left ..
  obtain ⟨ε,hε,hRecover⟩ := flight_frame_recover c hJ (hM.trans hMA) hη
  obtain ⟨δ,hδ,hPrice⟩ := flight_frame_priced hM ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),hPrice,hRecover] with l hl hP hR
  intro y hy hy' hH lam q u hs hi hu hu' hBand B P m G hB hP' hm hq hG e f he he' hFit hf
    H a z hCompare hVelocity
  have hl₁ := (by norm_num : (1:ℝ) ≤ 16).trans hl
  obtain ⟨ha,hA,hv,hCut,hz,heq,hOff⟩ := flight_frame_frozen c hM hl hs hi hu hu' hBand q
  obtain ⟨hw,hImpulse⟩ := hP hB hP' hm hq hG he he'
    (amplitude_ordinaryPacket lam (amplitude_smul (-Complex.I) hu)) hFit hCut
  have hSmooth := F.gradient.linearization_smoothEnergy hy hy' hf
  have hRate := tangent_vectorField_smooth hSmooth
  have hVel := (flight_frame_restore c hl₁).1 (B m + P (-Complex.I • G))
  simp only [flightFrameVelocity,one_smul] at hVelocity
  refine ⟨ha,hz,hR hH (fun v w hv hw => F.gradient.symmetric hy hv hw)
    ha hw hv (X_zero_iff.mp (hSmooth 0)) hz (X_zero_iff.mp (hVel 0))
    (X_zero_iff.mp (hRate 0)) heq hOff ?_ hCompare (hVelocity.trans hMA) hImpulse⟩
  exact hA.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hl₁))

end QG.Scalar.Fields
