import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The error from the configuration form and the exact weak correction
vanishes on the scheduled rim scales. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter
open scoped Topology

set_option autoImplicit false

/-- The first summand is the weighted direct-action error. The second
is the squared weak forcing price after normalizing the position axis. -/
theorem pilotRimShell_configurationScale {k ρ : ℝ} (hk : 0 < k) (A B : ℝ) :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let K := k * (N : ℝ)^(25/24 : ℝ)
      let r := ρ/(N : ℝ)
      (A * (1+K) + B * (1+r*(1+K))^2) / K^2 ≤ ε := by
  intro ε hε
  let K := fun N : ℕ => k * (N : ℝ)^(25/24 : ℝ)
  let r := fun N : ℕ => ρ/(N : ℝ)
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hK : Tendsto K atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 25/24)).comp hN).const_mul_atTop hk
  have hInv : Tendsto (fun N => (K N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hK
  have hr : Tendsto r atTop (𝓝 0) := by
    change Tendsto (fun N : ℕ => ρ/(N : ℝ)) atTop (𝓝 0)
    simpa only [r, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hN).const_mul ρ
  have hSum : Tendsto (fun N => (K N)⁻¹ + 1) atTop (𝓝 (0+1)) := hInv.add_const 1
  have h1 := (hInv.mul hSum).const_mul A
  have h2 := ((hInv.add (hr.mul hSum)).pow 2).const_mul B
  have h := h1.add h2
  simp only [zero_add, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
  filter_upwards [h.eventually_lt_const hε, hK.eventually_gt_atTop 0] with N hSmall hPos
  dsimp only
  change (A * (1+K N) + B * (1+r N*(1+K N))^2) / (K N)^2 ≤ ε
  convert hSmall.le using 1
  field_simp

end QG.Scalar.Measurements.Stations
