import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule

/-! Simultaneous choices of the carrier coefficients, constant and resolution. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.PilotSettings
open ScalarModel.Stations (frequency)

set_option autoImplicit false

/-- The carrier coefficients and common constant threshold are fixed
before the width law is chosen. A single tail of resolutions then
satisfies both the bands and the complete date schedule. -/
theorem exists_pilotChosenScheduleBands (D : Design) {t₀ d d' : ℝ}
    (ht₀ : 0 < t₀) (hd : 0 < d) (hd' : d < d') (carrierFloor separation : ℝ) :
    ∃ (κ : Fin 6 → ℝ) (M C₀ : ℝ), 0 < M ∧ 0 < C₀ ∧
      (∀ i, carrierFloor < κ i ∧ 1 ≤ κ i ∧ κ i ≤ M) ∧
      (∀ i j, i < j → max 2 separation * κ i < κ j) ∧
      ∀ C ≥ C₀, ∀ σ : ℕ → ℝ, σ =o[atTop] (fun N => pilotChosenShortUnit κ N 0) →
        ∃ N₀ : ℕ, ∀ N ≥ N₀,
          ∃ A : PilotChosenSchedule D κ N t₀ C, 3*σ N ≤ A.ready ∧
            Nonempty (PilotChosenBands N C d d' separation (fun i => κ i * frequency N i) M) := by
  obtain ⟨κ, M, Cb, hM, hCb, hκ, hSep, hBands⟩ :=
    exists_pilotChosenBands hd hd' carrierFloor separation
  have hκpos (i : Fin 6) : 0 < κ i := zero_lt_one.trans_le (hκ i).2.1
  obtain ⟨Cs, hCs, hDates⟩ :=
    exists_pilotChosenSchedule D κ hκpos ht₀ (fun _ => 0) (Asymptotics.isLittleO_zero _ _)
  refine ⟨κ, M, max Cb Cs, hM, hCb.trans_le (le_max_left _ _), hκ, hSep, ?_⟩
  intro C hC σ hσ
  obtain ⟨Nb, hNb⟩ := hBands C ((le_max_left _ _).trans hC)
  obtain ⟨Ns, hNs⟩ := hDates C ((le_max_right _ _).trans hC)
  obtain ⟨Nσ, hNσ⟩ := eventually_atTop.mp (hσ.bound (show (0 : ℝ) < 1/3 by norm_num))
  refine ⟨max (max Nb Ns) Nσ, fun N hN => ?_⟩
  obtain ⟨A, _⟩ := hNs N (((le_max_right _ _).trans (le_max_left _ _)).trans hN)
  have hWrite := hNσ N ((le_max_right _ _).trans hN)
  change ‖σ N‖ ≤ (1/3 : ℝ) * ‖pilotChosenShortUnit κ N 0‖ at hWrite
  rw [← A.ready_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos A.ready_pos] at hWrite
  exact ⟨A, by linarith [le_abs_self (σ N)],
    hNb N (((le_max_left _ _).trans (le_max_left _ _)).trans hN)⟩

end QG.Scalar.Measurements.Stations
