import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPoweredBanks
import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm

/-! A uniform launch offset for the coefficients of each installed grazing bank. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Boson QG.Boson.Labels

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

theorem pilotGrazingLaunchOffset {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {F : Geometry.EinsteinFlow c} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) (cost : Fin 6 → PilotGrazingInstalledCosts) {R : ℝ} (hR : 0 ≤ R) :
    ∃ O : Fin 6 → ℝ, (∀ i, 0 ≤ O i) ∧
    ∀ {w : Field x} {χ : Test} {H : Harmonics} {b : ℝ} {P : Prior e χ b H}
      (θ : P.box) (i : Fin 6) {N : ℕ} {C L K d cap ε ξ : ℝ} {z κ : Space3}
      {rawBand band : Annulus} {ι : Type} {G : ι → TT} {E : BumpFrame w},
      PilotGrazingInstalledBank (cost i) N C L K d cap ε ξ z κ rawBand band G E →
      ∀ {f : Amp}, Amplitude (toAmp c f) → normAmp (toAmp c f) ≤ R → ∀ t ∈ Ioo 0 P.time,
      ContDiffAt ℝ 1 (pilotGrazingFlightCoefficients S θ E K f) t ∧
        2*‖grazingQuadratureVector (pilotGrazingFlightCoefficients S θ E K f t)‖ ≤ O i := by
  obtain ⟨B, hB, transport⟩ := stationPrior_transport hF
  let synthesisBound (i : Fin 6) :=
    (2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar) * (Real.sqrt (cost i).high + (cost i).infrared)
  have hSynthesisBound (i : Fin 6) : 0 ≤ synthesisBound i :=
    mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) (cost i).infrared_nonneg)
  refine ⟨fun i => 2 * (synthesisBound i * B * R), fun i => ?_, ?_⟩
  · exact mul_nonneg zero_le_two
      (mul_nonneg (mul_nonneg (hSynthesisBound i) (zero_le_one.trans hB)) hR)
  · intro w χ H b P θ i N C L K d cap ε ξ z κ rawBand band ι G E bank f hf hNorm t ht
    obtain ⟨_, horizon, hHorizon, hInterval⟩ := stationPrior_interval hF θ
    obtain ⟨hTransport, hStrong⟩ := transport θ
    have hInitial : -horizon ≤ (0 : ℝ) := neg_nonpos.mpr (P.future.1.le.trans hHorizon)
    have hBounded s (hs : s ∈ Icc 0 P.time) a ha := ((hTransport s hs).1.2 a ha).1
    have hMatched s (hs : s ∈ Icc 0 P.time) := (hTransport s hs).2
    have hCoefficients := literalGrazing_transported_coefficients (K := K) F S (P.z θ.val)
      (fun _ => E) hInterval hInitial hHorizon hB (hSynthesisBound i) hBounded hMatched hStrong
      (fun _ v => (bank.synthesis v).1) hf hNorm false t ht
    exact ⟨hCoefficients.1, mul_le_mul_of_nonneg_left hCoefficients.2 zero_le_two⟩

end QG.Scalar.Measurements.Stations
