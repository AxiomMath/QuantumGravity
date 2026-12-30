import QG.Scalar.Measurements.Stations.StationPilotPackets

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
    {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {S : History → Tangent}

open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

/-- The occupied pilot is priced above any supplied finite incoming energy bound. -/
theorem stationPilotIncoming {F : Geometry.EinsteinFlow c}
    (hF : QG.Scalar.Integration.PilotBounds F e S) (hb : 0 < b)
    (Z : PilotSettings.Design) {B : ℝ} (hB : ∀ t, |Z.saturation t| ≤ B)
    (cost : Fin 6 → PilotGrazingInstalledCosts) (O κ : Fin 6 → ℝ)
    (hO : ∀ i, 0 ≤ O i) (hκ : ∀ i, 0 < κ i) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ {N : ℕ} {L : ℝ} (T : PilotPlan w P N L C),
      0 < L → 0 < N → T.h₀ = pilotChosenPulse → T.design = stationPilotDesign Z O hO C →
      (∀ i, T.K i = κ i * ScalarModel.Stations.frequency N i) →
      (∀ i : Fin 6, i.val < 2 → ∀ r,
        stationRimOffset (T.arms i r) pilotChosenPulse_train (T.design.offset i)) →
      ∀ {R₁ : ℝ}, StationPilotPackets S T cost R R₁ →
      ∀ σ base, MeanBound σ x.D.energy base → PilotPrice T σ base := by
  obtain ⟨size, rate, _, _, jets⟩ :=
    pilotGrazing_registeredBudgetJets (w := w) hF cost (fun _ => R) (fun _ => hR)
  obtain ⟨C₀, hC₀, cap⟩ :=
    stationPilotCap (w := w) (P := P) Z O size rate (fun _ => R) κ hO 0 0 B
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC N L T hL hN hPulse hDesign hFrequency hRim R₁ packets σ base incoming
  have hSaturation : ∀ t, |T.design.saturation t| ≤ B := by
    simpa only [hDesign, stationPilotDesign] using hB
  have hCarrier (i : Fin 6) (hi : 2 ≤ i.val) :
      T.K i ≤ κ i * (N : ℝ) ^ (9/4 : ℝ) := by
    rw [hFrequency, ScalarModel.Stations.frequency, ite_eq_right (not_lt_of_ge hi)]
  obtain ⟨hOffset, hSlope, hGrazing⟩ := jets T hL
  refine pilotPrice_of_reserved_normalized_variation (T := T) hL hb hN σ
    (A := 0) (writerAllowance := 0) incoming.2 le_rfl
    (by simpa only [add_zero] using incoming) (by simp only [mul_zero, le_refl])
    (fun i => pilotChosenPulse_train.offsetProfile (T.design.offset i)) hSaturation
    (fun i => 2 * (size i * R) * Real.sqrt C) (fun i => 2 * (rate i * R) * Real.sqrt C)
    κ hOffset hSlope (fun i => (hκ i).le) hCarrier ?_ ?_ (hGrazing packets.budget)
  · simpa [stationPriceCap] using cap C hC T hPulse hDesign
  · intro i r _ f y p site
    exact stationRimOffset.toProfile hL (hRim i (rimWindow_variation_data i r.val site).1 r.val)

end QG.Scalar.Measurements.Stations
