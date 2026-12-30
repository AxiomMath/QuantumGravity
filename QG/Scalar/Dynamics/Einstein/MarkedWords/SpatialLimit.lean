import QG.ScalarModel.Processes
import QG.Spectral.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniqueness of limiting spatial centres read from one momentum graph. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open QG.Spectral (graphUnique)

set_option autoImplicit false

/-- Two subpower momentum errors on the same unit column force the
difference of the corresponding flux centres to converge to zero. -/
theorem momentum_centres_agree {c : Constants} {x : Realized c} {L A B : ℕ → ℝ}
    {p r : ℕ → Amp} {u : ℕ → x.H.E} (hL : Tendsto L atTop atTop)
    (hu : ∀ n, ‖u n‖ = 1) (hA : subpower atTop L A 0) (hB : subpower atTop L B 0)
    (hp : ∀ᶠ n in atTop, ∀ j : Fin 3, ∃ y, Graph (x.C.momentum j) (u n) y ∧
      ‖y - (L n * flux (p n) j) • u n‖ ≤ A n)
    (hr : ∀ᶠ n in atTop, ∀ j : Fin 3, ∃ y, Graph (x.C.momentum j) (u n) y ∧
      ‖y - (L n * flux (r n) j) • u n‖ ≤ B n) :
    Tendsto (fun n => flux (p n) - flux (r n)) atTop (𝓝 0) := by
  change Tendsto (fun n => WithLp.toLp 2 (fun j : Fin 3 => flux (p n) j - flux (r n) j))
    atTop (𝓝 (WithLp.toLp 2 (0 : Fin 3 → ℝ)))
  apply ((PiLp.continuous_toLp 2 _).tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun n => flux (p n) j - flux (r n) j) atTop (𝓝 (0 : ℝ))
  have hDecay : Tendsto (fun n => 2 * L n ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp hL).const_mul (2 : ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp, hr, hL.eventually_gt_atTop 0, hA (1/2) (by norm_num),
    hB (1/2) (by norm_num), hDecay.eventually_lt_const hε]
    with n hPn hRn hLn hAn hBn hSmall
  obtain ⟨y, hy, hyA⟩ := hPn j
  obtain ⟨z, hz, hzB⟩ := hRn j
  rw [← graphUnique hy hz] at hzB
  let b := flux (p n) j
  let d := flux (r n) j
  have hDist : L n * |b - d| ≤ L n ^ (1/2 : ℝ) + L n ^ (1/2 : ℝ) := calc
    _ = ‖(L n * b) • u n - (L n * d) • u n‖ := by
      rw [← sub_smul, ← mul_sub, norm_smul, hu n, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos hLn]
    _ ≤ ‖(L n * b) • u n - y‖ + ‖y - (L n * d) • u n‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A n + B n := by
      rw [norm_sub_rev ((L n * b) • u n) y]
      exact add_le_add hyA hzB
    _ ≤ _ := add_le_add ((le_abs_self _).trans (by simpa only [zero_add] using hAn))
      ((le_abs_self _).trans (by simpa only [zero_add] using hBn))
  have hScale : L n * L n ^ (-(1/2) : ℝ) = L n ^ (1/2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (L n)]
    rw [← Real.rpow_add hLn]
    norm_num
  rw [← hScale, ← mul_add, ← two_mul] at hDist
  rw [Real.dist_eq, sub_zero]
  exact (le_of_mul_le_mul_left hDist hLn).trans_lt hSmall

end QG.Scalar.Dynamics.Einstein
