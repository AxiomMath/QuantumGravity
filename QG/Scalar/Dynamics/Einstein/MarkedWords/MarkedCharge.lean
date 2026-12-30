import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeDyadic

/-! Physical charge RMS at the limiting marked centre. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Radiation

set_option autoImplicit false

/-- Convergence of the fitted energy and flux transfers the subpower
centred graph estimate to RMS at the target charge centre. -/
theorem marked_charge_rms {c : Constants} {x : Realized c}
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (y z : ℕ → Amp)
    (hFlux : Tendsto (fun n => flux (y n) - flux (z n)) atTop (𝓝 0))
    (A a : ℕ → ℝ) (hA : Tendsto (fun n => A n - a n) atTop (𝓝 0))
    (u : ℕ → x.H.E) (hu : ∀ n, ‖u n‖ = 1)
    (T : ℕ → ℝ) (hT : subpower atTop L T 0)
    (hCharge : ∀ᶠ n in atTop,
      CenteredChargeBound x (L n • (A n, flux (y n))) (u n) (T n)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      chargeRms x (u n) (L n • (a n, flux (z n))) (L n * ε) := by
  intro ε hε
  let C (n : ℕ) : Four := (A n, flux (y n))
  let D (n : ℕ) : Four := (a n, flux (z n))
  have hCentre : Tendsto (fun n => C n - D n) atTop (𝓝 0) := by
    change Tendsto (fun n => (A n - a n, flux (y n) - flux (z n))) atTop (𝓝 (0, 0))
    exact hA.prodMk_nhds hFlux
  have hHalf : 0 < ε/2 := half_pos hε
  have hDecay : Tendsto (fun n => L n ^ (-(1/2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hL
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hT (1/2) (by norm_num),
    hDecay.eventually_lt_const hHalf, hCentre.norm.eventually_lt_const (by simpa only [norm_zero] using hHalf),
    hCharge] with n hLn hTn hSmall hMove hCentered
  have hL₀ := zero_lt_one.trans_le hLn
  have hPrice : T n < L n * (ε/2) := by
    calc
      _ ≤ L n ^ (1/2 : ℝ) := (le_abs_self _).trans (by simpa only [zero_add] using hTn)
      _ = L n ^ (1 : ℝ) * L n ^ (-(1/2) : ℝ) := by
        rw [← Real.rpow_add hL₀]
        norm_num
      _ = L n * L n ^ (-(1/2) : ℝ) := by rw [Real.rpow_one]
      _ < _ := mul_lt_mul_of_pos_left hSmall hL₀
  have hCentered' : CenteredChargeBound x (L n • C n) (u n) (T n) := hCentered
  apply (hCentered'.recenter (C' := L n • D n)).rms
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL₀.le, hu n, mul_one]
  calc
    _ < L n * (ε/2) + L n * (ε/2) :=
      add_lt_add hPrice (mul_lt_mul_of_pos_left hMove hL₀)
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
