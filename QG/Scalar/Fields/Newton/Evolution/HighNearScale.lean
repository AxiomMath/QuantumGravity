import QG.Canonical.CellRegion
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowRate
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage

/-! Scale, stage and rate bounds for a near dyad at the moving energy floor. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open Canonical.CellRegion (scale)
open Canonical.RadialDelay (Windows)
open Scattering (TrialOnsets)
open QG.Scalar.Dynamics.Radiation (broadShareStage broad_share_stage_top)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost newton_window_rate)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The strict upper edge of a stage interval leaves room for a fixed
power of its radius through the end of the next stage. -/
private theorem high_near_stage_power {W : Windows} (hW : TrialOnsets W) :
    ∀ᶠ x : ℝ in atTop, W.stage (x^33) ≤ W.stage x + 1 := by
  obtain ⟨d, hFour, hGrow, hAt⟩ := hW.levels
  let R (k : ℕ) := (2 : ℝ) ^ d k
  have hR (k : ℕ) : 1 < R k := (by norm_num : (1 : ℝ) < 4).trans_le (hFour k)
  have hOnset (k : ℕ) : W.stage (R k) = k + 3 := by
    refine hAt k _ ⟨le_rfl, ?_⟩
    exact (lt_self_pow₀ (hR k) (by omega : 1 < k + 5)).trans_le (hGrow k)
  filter_upwards [W.unbounded.eventually_ge_atTop 36, eventually_ge_atTop (1 : ℝ)]
    with x hx hOne
  let k := W.stage x - 2
  have hxR : x < R k := by
    by_contra! h
    have hStage := W.increasing h
    rw [hOnset] at hStage
    dsimp only [k] at hStage
    omega
  have hNext : x^33 < R (k + 1) := calc
    _ < R k ^ 33 := pow_lt_pow_left₀ hxR (zero_le_one.trans hOne) (by decide)
    _ ≤ R k ^ (k + 5) := pow_le_pow_right₀ (hR k).le (by dsimp only [k]; omega)
    _ ≤ _ := hGrow k
  have hStage : W.stage (x^33) ≤ k + 3 := by
    rcases le_total (x^33) (R k) with h | h
    · exact (W.increasing h).trans_eq (hOnset k)
    · exact (hAt k _ ⟨h, hNext⟩).le
  dsimp only [k] at hStage
  omega

/-- Geometric bounds for the actual stage and radius of a near dyad. -/
structure HighNearScale (W : Windows) (L : ℝ) (i : ℕ) : Prop where
  band : scale i ∈ Icc (L ^ (98/100 : ℝ)) (L ^ (32 : ℝ))
  stageLower : broadShareStage W L ≤ (W.stage (scale i) : ℝ)
  stageUpper : (W.stage (scale i) : ℝ) ≤ broadShareStage W L + 1
  reciprocal : L ≤ (W.stage (scale i) + 1 : ℝ)^7 * scale i
  upper : scale i ≤ (W.stage (scale i) + 1 : ℝ) * L

/-- Every dyad in the near list lies at the share stage or the next
stage. Both index cutoffs are uniform over the allowed incident energies. -/
theorem high_near_scale {W : Windows} (hW : TrialOnsets W) {a c₀ : ℝ}
    (ha : 0 < a) (hc₀ : 0 < c₀) (i₀ j₀ : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ e ≤ (2 : ℝ), c₀ * (broadShareStage W L)^(-6 : ℝ) ≤ e →
      L^(99/100 : ℝ)/4 ≤ L * e → ∀ i : ℕ, L * e / 4 ≤ a * scale i →
        a * scale i ≤ 4 * (L * e) → i₀ ≤ i ∧ j₀ ≤ W.stage (scale i) ∧ HighNearScale W L i := by
  have hTop := broad_share_stage_top W
  have hRadius := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 98/100)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (8/a),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).eventually_ge_atTop (16*a),
    hRadius.eventually_ge_atTop (scale i₀), hRadius.eventually (high_near_stage_power hW),
    hTop.eventually_ge_atTop 1, hTop.eventually_ge_atTop (j₀ : ℝ),
    hTop.eventually_ge_atTop (4*a/c₀), hTop.eventually_ge_atTop (8/a)]
    with L hL hSize hGain hLateDyad hStage hOne hLateStage hReciprocal hUpper
  intro e he hFloor hClock i hiLow hiHigh
  have hL₀ := zero_lt_one.trans_le hL
  have hBandLower : L^(98/100 : ℝ) ≤ scale i := by
    apply le_of_mul_le_mul_left _ ha
    calc
      a * L^(98/100 : ℝ) = (16*a) * L^(98/100 : ℝ)/16 := by ring
      _ ≤ L^(1/100 : ℝ) * L^(98/100 : ℝ)/16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGain (by positivity)) (by norm_num)
      _ = L^(99/100 : ℝ)/4/4 := by
        rw [← Real.rpow_add hL₀, show (1/100 : ℝ) + 98/100 = 99/100 by norm_num]
        ring
      _ ≤ L * e / 4 := div_le_div_of_nonneg_right hClock (by norm_num)
      _ ≤ _ := hiLow
  have hLinear : scale i ≤ (8/a) * L := by
    apply le_of_mul_le_mul_left _ ha
    calc
      a * scale i ≤ 4 * (L * e) := hiHigh
      _ ≤ 4 * (L * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he hL₀.le) (by norm_num)
      _ = a * ((8/a) * L) := by
        field_simp
        norm_num
  have hBandUpper : scale i ≤ L^(32 : ℝ) := calc
    _ ≤ (8/a) * L := hLinear
    _ ≤ L * L := mul_le_mul_of_nonneg_right hSize hL₀.le
    _ = L^(2 : ℝ) := by rw [Real.rpow_two, pow_two]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  let n := broadShareStage W L
  let j := W.stage (scale i)
  have hn₀ : 0 < n := zero_lt_one.trans_le hOne
  have hStageLower : n ≤ (j : ℝ) := Nat.cast_le.mpr (W.increasing hBandLower)
  have hStageUpper : (j : ℝ) ≤ n + 1 := by
    have hDyad : scale i ≤ (L^(98/100 : ℝ))^33 := hBandUpper.trans (by
      rw [← Real.rpow_mul_natCast hL₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
    dsimp only [n, j, broadShareStage]
    exact_mod_cast (W.increasing hDyad).trans hStage
  have hIndex : n ≤ (j + 1 : ℝ) := hStageLower.trans (le_add_of_nonneg_right zero_le_one)
  have hPower : c₀ ≤ e * n^6 := by
    change c₀ * n^(-6 : ℝ) ≤ e at hFloor
    rw [Real.rpow_neg hn₀.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv] at hFloor
    exact (div_le_iff₀ (pow_pos hn₀ 6)).mp hFloor
  have hDemand : L * c₀ ≤ (4*a) * (n^6 * scale i) := calc
    _ ≤ L * (e * n^6) := mul_le_mul_of_nonneg_left hPower hL₀.le
    _ = (L * e) * n^6 := by ring
    _ ≤ (a * scale i * 4) * n^6 := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hiLow) (by positivity)
    _ = _ := by ring
  have hPay : L ≤ n^7 * scale i := by
    apply le_of_mul_le_mul_right _ hc₀
    calc
      _ ≤ (4*a) * (n^6 * scale i) := hDemand
      _ ≤ (n*c₀) * (n^6 * scale i) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hc₀).mp hReciprocal) (by dsimp only [scale]; positivity)
      _ = _ := by ring
  have hMono : StrictMono scale := pow_right_strictMono₀ (by norm_num)
  exact ⟨hMono.le_iff_le.mp (hLateDyad.trans hBandLower),
    Nat.cast_le.mp (hLateStage.trans hStageLower), ⟨⟨hBandLower, hBandUpper⟩,
      hStageLower, hStageUpper, hPay.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hn₀.le hIndex 7) (by dsimp only [scale]; positivity)),
      hLinear.trans (mul_le_mul_of_nonneg_right (hUpper.trans hIndex) hL₀.le)⟩⟩

/-- One bound on the scale pays the exponential price at every near
dyad, for any fixed coefficient and any positive exponent. -/
theorem high_near_rate {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {W : Windows} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    (hW : TrialOnsets W) {a c₀ : ℝ} (ha : 0 < a) (hc₀ : 0 < c₀)
    (i₀ j₀ : ℕ) (C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, ∀ e ≤ (2 : ℝ), c₀ * (broadShareStage W L)^(-6 : ℝ) ≤ e →
      L^(99/100 : ℝ)/4 ≤ L * e → ∀ i : ℕ, L * e / 4 ≤ a * scale i →
        a * scale i ≤ 4 * (L * e) → i₀ ≤ i ∧ j₀ ≤ W.stage (scale i) ∧ HighNearScale W L i ∧
          Real.exp (C * (1 + |rate (W.stage (scale i))|)) ≤ L^ξ := by
  have hPrice := (newton_window_rate windows).2 (98/100) 32 (max C 0) ξ
    (by norm_num) (by norm_num) (le_max_right _ _) hξ
  filter_upwards [high_near_scale hW ha hc₀ i₀ j₀, hPrice] with L hScale hRate
  intro e he hFloor hClock i hiLow hiHigh
  obtain ⟨hi, hj, hNear⟩ := hScale e he hFloor hClock i hiLow hiHigh
  refine ⟨hi, hj, hNear, ?_⟩
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity))).trans (hRate _ hNear.band)

end QG.Scalar.Fields
