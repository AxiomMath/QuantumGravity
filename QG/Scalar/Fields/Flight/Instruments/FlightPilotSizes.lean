import QG.Scalar.Measurements.Stations.Writing.StationPilotBudget

/-! Bounds uniform over the literal arms of a fixed pilot design. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Stations
open QG.Scalar.Measurements.Stations (stationPilotBudget)
open private pilot_levels_le from QG.Scalar.Measurements.Stations.Writing.PilotSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Bound both the number of levels and the pulse height times the arm
duration, using the rim normalization and the grazing time horizon. -/
theorem flight_pilot_sizes (D : Canonical.PilotSettings.Design) {h : ℝ → ℝ}
    (hh : ScalarModel.Stations.probeShape h) {C T₀ : ℝ} (hC : 1 ≤ C) (hT : 0 ≤ T₀)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ H > (0:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {modes : Harmonics}
      {P : Prior e χ b modes} {L : ℝ} (T : PilotPlan w P N L C),
      T.design = D → T.h₀ = h → P.time ≤ T₀ → ∀ (i : Fin 6) (r : ScalarModel.Stations.Record),
        let a := T.arms i r
        a.P ≤ ⌊C * (N:ℝ)^4⌋₊ ∧ ∀ s : ℝ,
          (a.stop - a.start) * (Real.sqrt a.P * |a.h s|) ≤ H := by
  obtain ⟨H₀, hH₀, hBase, _, _, hGrazing⟩ :=
    stationPilotBudget D hh hC (B := 0) (M := 1) (A := 0)
      le_rfl zero_lt_one le_rfl hT
  let n := (N : ℝ)
  let S := Real.sqrt (C * n^4)
  have hFactor : 1 ≤ 1 + n*T₀ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) hT)
  refine ⟨H₀ * (1 + n*T₀) * (1 + S), by positivity, ?_⟩
  intro c x w e b χ modes P L T hDesign hShape hTime i r a
  let τ := a.stop-a.start
  have hτ : 0 < τ := sub_pos.mpr a.forward
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hLevels : a.P = ScalarModel.Stations.levels N i (T.K i) :=
    ((T.limits.2.2 i r).2.2).1
  have hP : (a.P : ℝ) ≤ C*n^4 := by
    rw [hLevels]
    exact pilot_levels_le T hN' hC i
  have hSqrt : Real.sqrt a.P ≤ 1 + S :=
    (Real.sqrt_le_sqrt hP).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨Nat.le_floor hP, ?_⟩
  intro s
  have hPulse : τ * |a.h s| ≤ H₀ * (1+n*T₀) := by
    cases hSite : T.sites i r with
    | rim f y p =>
      obtain ⟨_, _, _, _, _, hWindow⟩ := (T.limits.2.2 i r).2.2
      rw [hSite] at hWindow
      obtain ⟨_, _, _, _, hRim, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hWindow
      calc
        τ * |a.h s| = |h ((s-a.start)/τ)| := by
          rw [show a.h = (fun s => T.h₀ ((s-a.start)/τ)/τ) from hRim, hShape,
            abs_div, abs_of_pos hτ, ← mul_div_assoc, mul_comm τ, mul_div_cancel_right₀ _ hτ.ne']
        _ ≤ H₀ := hBase _
        _ ≤ H₀ * (1+n*T₀) := le_mul_of_one_le_right hH₀.le hFactor
    | grazing y p u date E =>
      have hHeight := ((hGrazing hN T hDesign hTime i r).2 hSite).1 s
      have hStart : 0 ≤ a.start := T.limits.1.trans (T.limits.2.2 i r).1
      have hStop : a.stop ≤ T₀ :=
        (T.limits.2.2 i r).2.1.trans (T.limits.2.1.le.trans hTime)
      have hDuration : τ ≤ T₀ := (sub_le_self _ hStart).trans hStop
      calc
        τ * |a.h s| ≤ T₀ * (H₀*n) := mul_le_mul hDuration hHeight (abs_nonneg _) hT
        _ = H₀ * (n*T₀) := by ring
        _ ≤ H₀ * (1+n*T₀) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hH₀.le
  calc
    τ * (Real.sqrt a.P * |a.h s|) = (τ * |a.h s|) * Real.sqrt a.P := by ring
    _ ≤ (H₀ * (1+n*T₀)) * (1+S) :=
      mul_le_mul hPulse hSqrt (Real.sqrt_nonneg _) (mul_nonneg hH₀.le (zero_le_one.trans hFactor))

end QG.Scalar.Fields
