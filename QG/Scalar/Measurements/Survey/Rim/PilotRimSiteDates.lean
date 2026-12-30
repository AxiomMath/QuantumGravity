import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two stationary powered supports shrink faster than the launch depth. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.PilotSettings ScalarModel.Stations

set_option autoImplicit false

theorem PilotChosenSchedule.rim_support_subset {D : Design} {κ : Fin 6 → ℝ}
    {N : ℕ} {t₀ C : ℝ} (A : PilotChosenSchedule D κ N t₀ C)
    {i : Fin 6} (hi : i.val < 2) {h₀ : ℝ → ℝ} (h : probeShape h₀) :
    let d := pilotChosenRimDuration D N i (κ i * frequency N i)
    tsupport (fun t => h₀ ((t-A.start i)/d)/d) ⊆ Icc (A.start i) (A.stop i) := by
  intro d
  have hd : 0 < d := by
    change 0 < pilotChosenRimDuration D N i (κ i * frequency N i)
    linarith [A.forward i, A.rimStop i hi]
  apply closure_minimal _ isClosed_Icc
  intro t ht
  change h₀ ((t-A.start i)/d)/d ≠ 0 at ht
  have hq := h.2.1 (subset_closure (s := Function.support h₀)
    (show h₀ ((t-A.start i)/d) ≠ 0 from fun hz => ht (by rw [hz, zero_div])))
  have hlo := (lt_div_iff₀ hd).mp hq.1
  have hhi := (div_lt_iff₀ hd).mp hq.2
  rw [A.rimStop i hi]
  change A.start i ≤ t ∧ t ≤ A.start i + d
  constructor <;> linarith

/-- One resolution threshold controls both stops for every permitted schedule. -/
theorem eventually_pilotRim_stop_le (D : Design) (κ : Fin 6 → ℝ)
    (hκ : ∀ i, 0 < κ i) {m ρ : ℝ} (hm : 0 ≤ m) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧
      ∀ {t₀ C : ℝ} (A : PilotChosenSchedule D κ N t₀ C)
      (i : Fin 6), i.val < 2 → m * A.stop i ≤ ρ / N := by
  let a (i : Fin 6) := (pilotChosenRimStartFactor D κ i + D.rimX (decide (i ≠ 0))) / κ i
  let S := ∑ i, |a i|
  have hS (i : Fin 6) : a i ≤ S :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i))
  have hLimit : Tendsto (fun N : ℕ => m * S * gridScale N) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, gridScale, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/24)).comp
        tendsto_natCast_atTop_atTop).const_mul (m*S)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLimit.eventually_le_const hρ] with N hN hSmall
  refine ⟨hN,?_⟩
  intro t₀ C A i hi
  have hPos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hFreq : (N : ℝ) ≤ frequency N i := by
    simp only [frequency, hi, ↓reduceIte]
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1 : ℝ) ≤ 25/24 by norm_num)
  have hGrid : 0 ≤ gridScale N := Real.rpow_nonneg hPos.le _
  have ha : 0 ≤ a i := by
    dsimp only [a]
    exact div_nonneg (add_nonneg (A.rimStartFactor_pos i hi).le
      (D.rimXPositive _).le) (hκ i).le
  have hStop : A.stop i = a i * gridScale N / frequency N i := by
    rw [A.rimStop i hi, A.rimStart i hi]
    simp only [a, pilotChosenRimDuration, pilotChosenShortUnit]
    ring
  rw [hStop]
  calc
    m * (a i * gridScale N / frequency N i)
        = m * a i * gridScale N / frequency N i := by ring
    _ ≤ m * a i * gridScale N / N :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hm ha) hGrid) hPos hFreq
    _ ≤ ρ / N := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS i) hm) hGrid).trans hSmall)
      hPos.le


/-- The prescribed tangential carrier has a growing product with the
stationary support radius. -/
theorem pilotRim_carrier_scale (D : Design) (κ : Fin 6 → ℝ) {N : ℕ} (hN : 0 < N)
    {i : Fin 6} (hi : i.val < 2) :
    (κ i * frequency N i) * (D.depth/(8*N)) =
      (κ i * D.depth/8) * (N : ℝ)^(1/24:ℝ) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hPower : (N : ℝ)^(25/24:ℝ) / N = (N : ℝ)^(1/24:ℝ) := by
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hn]
    norm_num
  simp only [frequency,hi,↓reduceIte,← hPower]
  ring

end QG.Scalar.Measurements.Stations
