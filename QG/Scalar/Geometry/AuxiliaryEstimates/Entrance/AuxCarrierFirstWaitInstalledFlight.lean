import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitFlight
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleComparison

/-! The original first wait has a flight on the original glued slab. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The selected local cutoff orbits supply all orders for the same
phasewise Einstein–scalar flight and entrance charge. -/
theorem eventually_exists_carrierFirstWait_flight_of_stationaryWindow
    (c : Constants) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B η δ : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ Gmax CM CZ B' K : ℝ, 0 ≤ B' ∧ 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M 7 S Gmax CM CZ η (5 * (1 + 7) + 1) o),
        let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a, E.development) ∧
        CarrierWholeSpaceSlab c 7 E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion 7 (5 * (1 + 7) + 1) o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        (∀ o, CarrierUncutRatePrices 7 (A o).evolution.state) ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧ Lab.EndCharge c (Z θ) (-1) p ∧
            Lab.Flight c (Z θ) (Icc (-2) 5) p := by
  have hRates : CarrierUncutStateProperty P M 7 (CarrierUncutRatePrices 7) := by
    intro B₀ hB₀
    exact (eventually_carrierUncutComparison_allOrder_rates P M hB₀).mono
      fun _ hS Q hSQ hρ => hS (Q := Q) (ρ := 7) hSQ hρ
  obtain ⟨Gmax, CM, CZ, B', K, hB', hK, hSelect⟩ :=
    eventually_exists_carrierFirstWait_flight_of_stationaryWindow_with_state_property c P M hB W hη hηδ hδ (CarrierUncutRatePrices 7) hRates
  refine ⟨Gmax, CM, CZ, B', K, hB', hK, hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a, E, F, A, hSolve, hAux, hGraph, he, hSelected, hF, hGerm, hRates, hPhase⟩ :=
    hS Q hSQ hQ d hd
  refine ⟨a, E, F, A, hSolve, hAux, hGraph, he, hSelected, hF, hGerm, hRates, ?_⟩
  intro θ
  obtain ⟨hSlab, p, hSize, hCharge, hFlight⟩ := hPhase θ
  exact ⟨hSlab, p, hSize, hCharge, hFlight hRates⟩

theorem eventually_exists_carrierFirstWait_flight
    (c : Constants) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B η δ : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ Gmax CM CZ B' K : ℝ, 0 ≤ B' ∧ 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M 7 S Gmax CM CZ η (5 * (1 + 7) + 1) o),
        let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        (∀ o, CarrierUncutRatePrices 7 (A o).evolution.state) ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧ Lab.EndCharge c (Z θ) (-1) p ∧
            Lab.Flight c (Z θ) (Icc (-2) 5) p := by
  obtain ⟨Gmax, CM, CZ, B', K, hB', hK, hSelect⟩ :=
    eventually_exists_carrierFirstWait_flight_of_stationaryWindow c P M hB (carrierStationaryWindow c B hB) hη hηδ hδ
  refine ⟨Gmax, CM, CZ, B', K, hB', hK, hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a, E, F, A, hSolve, hAux, hGraph, he, _, _, _, hRates, hPhase⟩ := hS Q hSQ hQ d hd
  exact ⟨a, E, F, A, hSolve, hAux, hGraph, he, hRates, hPhase⟩

end QG.Scalar.Geometry.AuxiliaryPrice
