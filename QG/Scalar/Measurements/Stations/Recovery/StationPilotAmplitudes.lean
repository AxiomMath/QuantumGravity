import QG.Scalar.Measurements.Stations.Recovery.StationBandSpaces
import QG.Scalar.Measurements.Survey.Apparatus.PilotCoefficientAnalysis

/-! Uniform amplitude bounds at the actual rim mark and the predicted grazing marks. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission (GrazingTensorHigh GrazingTensorInfrared grazingQuadratureVector)

set_option autoImplicit false

open QG.Boson.Labels (fieldScale)
open QG.Scalar.Laboratory.NativePilotAdmission
  (grazingSynthesis_of_tensorBounds pilotTransportedCoefficients_norm_le)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds

set_option maxHeartbeats 1000000

theorem StationAngularTransport.pilotAmplitudes {c : Constants} {x : Realized c}
    {w : Field x} {e : Canonical.Background x} {b : ℝ} {χ : Test}
    {P : Prior e χ b Barriers.modes} {K C R : ℝ} {S : History → Tangent}
    (h : StationAngularTransport S P K) (hK : 1 ≤ K) (hC : 1 ≤ C) (hR : 0 ≤ R)
    (W : PilotGrazingInstalledCosts) :
    ∃ A ≥ (0:ℝ), ∀ {N : ℕ} {L : ℝ} (T : PilotPlan w P N L C), 0 < L →
    ∀ (i : Fin 6) (r : ScalarModel.Stations.Record), pairedFlight S T i r →
      let a := T.arms i r
      (∀ {f y p}, T.sites i r = .rim f y p → normAmp (a.axis a.start) ≤ R →
        ∀ (β : P.box) (t : ℝ), t ∈ tsupport a.h →
          normAmp (returnedAxis S P a β.val t) ≤ A) ∧
      ∀ {y p u date E}, T.sites i r = .grazing y p u date E →
        ∀ side, GrazingTensorHigh (E side) (T.K i) W.high →
        GrazingTensorInfrared (E side) (T.K i) W.infrared →
        ∀ t ∈ bumpDates u (date side), ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ A := by
  let B := (2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar) * (Real.sqrt W.high + W.infrared)
  let A := K * R + B * K * C
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB : 0 ≤ B := by
    have hInfrared := W.infrared_nonneg
    dsimp only [B]
    positivity
  have hRim₀ : 0 ≤ K * R := mul_nonneg hK₀ hR
  have hGrazing₀ : 0 ≤ B * K * C := mul_nonneg (mul_nonneg hB hK₀) hC₀
  refine ⟨A, add_nonneg hRim₀ hGrazing₀, ?_⟩
  intro N L T hL i r hFlight a
  constructor
  · intro f y p hSite hRim β t ht
    have ht' := a.valid.2.1 ht
    have hStart : 0 ≤ a.start := T.limits.1.trans (T.limits.2.2 i r).1
    have hStop : a.stop ≤ P.time := (T.limits.2.2 i r).2.1.trans T.limits.2.1.le
    have hDate : t ∈ Icc 0 P.time := ⟨hStart.trans ht'.1, ht'.2.trans hStop⟩
    obtain ⟨_, _, _, _, _, hWindow⟩ := (T.limits.2.2 i r).2.2
    rw [hSite] at hWindow
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _, _, _⟩ := hWindow
    have hAxisEq : a.axis t = a.axis a.start := (hAxis t).trans (hAxis a.start).symm
    calc
      _ ≤ K * normAmp (a.axis t) := ((h β t hDate).1.2 _ (a.valid.2.2 t)).2
      _ ≤ K * R := by rw [hAxisEq]; exact mul_le_mul_of_nonneg_left hRim hK₀
      _ ≤ A := le_add_of_nonneg_right hGrazing₀
  intro y p u date E hSite side hHigh hInfrared t ht
  unfold pairedFlight at hFlight
  rw [hSite] at hFlight
  obtain ⟨f, hf, hNorm, hMatch⟩ := hFlight
  have hDate := Ioo_subset_Icc_self (pilotGrazing_registeredJetDates T hSite side ht)
  have hEndpoint := (grazingWindow_data T i r hSite).1 side
  have hSynthesis (v : Fin (E side).n → Bool → ℝ) :=
    (grazingSynthesis_of_tensorBounds (E side) hL (grazingCarrier_positive hSite)
      W.high_nonneg W.infrared_nonneg hEndpoint.2.2.2.2.1 hHigh hInfrared v).1
  rw [hMatch side t ht]
  exact (pilotTransportedCoefficients_norm_le S i r (E side)
    (h (T.predict i r) t hDate).1 hB hSynthesis hf hNorm).trans
    (le_add_of_nonneg_left hRim₀)

end QG.Scalar.Measurements.Stations
