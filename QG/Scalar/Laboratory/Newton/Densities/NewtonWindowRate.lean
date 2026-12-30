import QG.Scalar.Integration.Propagation.RegisteredWindowSelection

/-! A stage cost giving uniform subpower bounds on exponential prices. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

set_option autoImplicit false

/-- The combined cost pays for the original tests and the stage-dependent
exponential price. -/
def newtonWindowCost (cost rate : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (cost j) (Real.exp ((j + 1 : ℝ) * (1 + |rate j|)))

/-- The window retains its original tests. On each polynomial range of
radii, its exponential prices are eventually bounded by any positive power. -/
theorem newton_window_rate {A : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    {W : Canonical.RadialDelay.Windows} {first : ℕ}
    (h : WindowTests A (newtonWindowCost cost rate) W first) :
    WindowTests A cost W first ∧
      ∀ α β C ε : ℝ, 0 < α → 0 < β → 0 ≤ C → 0 < ε →
        ∀ᶠ L : ℝ in atTop, ∀ u ∈ Set.Icc (L ^ α) (L ^ β),
          Real.exp (C * (1 + |rate (W.stage u)|)) ≤ L ^ ε := by
  refine ⟨fun r hr => ⟨(le_max_left _ _).trans (h r hr).1, (h r hr).2⟩, ?_⟩
  intro α β C ε hα hβ _ hε
  let δ := ε / β
  have hδ : 0 < δ := div_pos hε hβ
  have hFloor := tendsto_rpow_atTop hα
  have hStage : Tendsto (fun L : ℝ => (W.stage (L ^ α) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp hFloor)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hFloor.eventually_ge_atTop ((2 : ℝ)^first),
    hStage.eventually_ge_atTop (C / δ)] with L hL hFirst hIndex
  intro u hu
  have hCast : (W.stage (L ^ α) : ℝ) ≤ (W.stage u : ℝ) := by
    exact_mod_cast W.increasing hu.1
  have hCoeff : C ≤ (W.stage u + 1 : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hIndex.trans (hCast.trans (le_add_of_nonneg_right zero_le_one)))
  have hCost : Real.exp ((W.stage u + 1 : ℝ) * (1 + |rate (W.stage u)|)) ≤ u :=
    (le_max_right _ _).trans (h u (hFirst.trans hu.1)).1
  have hPrice : C * (1 + |rate (W.stage u)|) ≤
      ((W.stage u + 1 : ℝ) * (1 + |rate (W.stage u)|)) * δ :=
    (mul_le_mul_of_nonneg_right hCoeff (by positivity)).trans_eq (mul_right_comm _ _ _)
  calc
    _ ≤ Real.exp (((W.stage u + 1 : ℝ) * (1 + |rate (W.stage u)|)) * δ) :=
      Real.exp_le_exp.mpr hPrice
    _ ≤ (L ^ β) ^ δ := by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le (hCost.trans hu.2) hδ.le
    _ = L ^ ε := by
      rw [← Real.rpow_mul hL.le, show β * δ = ε from mul_div_cancel₀ ε hβ.ne']

end QG.Scalar.Laboratory
