import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPrices
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowRate

/-! Exponential and graph bounds for prices taken at the selected windows. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

set_option autoImplicit false

/-- The price is bounded by a stage rate at a radius in the opening range. -/
def NewtonWindowPrice (W : Canonical.RadialDelay.Windows) (rate : ℕ → ℝ)
    (α β C L D : ℝ) : Prop :=
  ∃ u ∈ Set.Icc (L ^ α) (L ^ β), D ≤ C * (1 + |rate (W.stage u)|)

/-- One tail controls the signed time price, the two-colour amplification,
and the opening graph bound for all prices in the selected windows. -/
theorem newton_window_prices {A : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    {W : Canonical.RadialDelay.Windows} {first : ℕ} {α β C : ℝ}
    (h : WindowTests A (newtonWindowCost cost rate) W first)
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (t : ℝ) {p : ℝ} (hp : 17 ≤ p) :
    ∀ᶠ L : ℝ in atTop, ∀ {M N : ℝ}, 0 ≤ M → 0 ≤ N →
      NewtonWindowPrice W rate α β C L M → NewtonWindowPrice W rate α β C L N →
      Real.exp (|t| * M + 1) ≤ L ^ (1 / 64 : ℝ) ∧
        (∀ a ≥ (0 : ℝ), a * Real.exp (M + 1) * Real.exp (N + 1) ≤ a * L ^ (1 / 64 : ℝ)) ∧
        let θ := 1 / (64 * p)
        (1 + L ^ θ) ^ p * Real.exp (M + 1) * Real.exp (N + 1) ≤ L ^ (1 / 4 : ℝ) := by
  let s := max 1 |t|
  have hs : 0 ≤ s := zero_le_one.trans (le_max_left _ _)
  have hε : (0 : ℝ) < 1 / 256 := by norm_num
  have hRate := (newton_window_rate h).2 α β (s * C) (1 / 256) hα hβ (mul_nonneg hs hC) hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hRate,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (Real.exp 1), newton_turn_prices hp zero_lt_one]
    with L hL hPrice hExp hTurn
  intro M N hM₀ hN₀ hM hN
  have hL₀ := zero_lt_one.trans_le hL
  have hUniform {D : ℝ} (hD : NewtonWindowPrice W rate α β C L D) :
      Real.exp (s * D + 1) ≤ L ^ (1 / 128 : ℝ) := by
    obtain ⟨u, hu, huD⟩ := hD
    have hBase : Real.exp (s * D) ≤ L ^ (1 / 256 : ℝ) := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huD hs)).trans ?_
      simpa only [mul_assoc] using hPrice u hu
    rw [Real.exp_add]
    calc
      _ ≤ L ^ (1 / 256 : ℝ) * L ^ (1 / 256 : ℝ) :=
        mul_le_mul hBase hExp (Real.exp_pos _).le (Real.rpow_nonneg hL₀.le _)
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  have hUnsigned {D : ℝ} (hD₀ : 0 ≤ D) (hD : NewtonWindowPrice W rate α β C L D) :
      Real.exp (D + 1) ≤ L ^ (1 / 128 : ℝ) := by
    have hD' : D ≤ s * D := le_mul_of_one_le_left hD₀ (le_max_left _ _)
    exact (Real.exp_le_exp.mpr (add_le_add hD' le_rfl)).trans (hUniform hD)
  have hPair : Real.exp (M + 1) * Real.exp (N + 1) ≤ L ^ (1 / 64 : ℝ) := calc
    _ ≤ L ^ (1 / 128 : ℝ) * L ^ (1 / 128 : ℝ) :=
      mul_le_mul (hUnsigned hM₀ hM) (hUnsigned hN₀ hN) (Real.exp_pos _).le
        (Real.rpow_nonneg hL₀.le _)
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  have hTime : Real.exp (|t| * M + 1) ≤ L ^ (1 / 64 : ℝ) := by
    have hMul : |t| * M ≤ s * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀
    exact ((Real.exp_le_exp.mpr (add_le_add hMul le_rfl)).trans (hUniform hM)).trans
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hOne : 1 ≤ L ^ (1 / 64 : ℝ) := Real.one_le_rpow hL (by norm_num)
  refine ⟨hTime, ?_, ?_⟩
  · intro a ha
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hPair ha
  · intro θ
    rw [mul_assoc]
    exact (hTurn (b := 1) (c := 1) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      zero_lt_one zero_lt_one hPair hOne hOne).1

/-- The signed time price at a single selected window. -/
theorem newton_window_time_price {A : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    {W : Canonical.RadialDelay.Windows} {first : ℕ} {α β C : ℝ}
    (h : WindowTests A (newtonWindowCost cost rate) W first)
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (t : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {M : ℝ}, 0 ≤ M → NewtonWindowPrice W rate α β C L M →
      Real.exp (|t| * M + 1) ≤ L ^ (1 / 64 : ℝ) :=
  (newton_window_prices h hα hβ hC t (p := 17) le_rfl).mono fun _ hPrices _ hM₀ hM =>
    (hPrices hM₀ hM₀ hM hM).1

end QG.Scalar.Laboratory
