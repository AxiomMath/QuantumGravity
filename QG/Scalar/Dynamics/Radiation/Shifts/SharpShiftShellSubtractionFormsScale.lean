import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActive

/-! Frequency separation at the filling and hard thresholds. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering

namespace QG.Scalar.Dynamics.Radiation

open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false

theorem shell_subtraction_filling_separation (c : Constants) {C₀ ρ α β : ℝ}
    (hC₀ : 0 < C₀) (hGap : 2*α < 1-ρ) :
    ∀ᶠ d : ℝ in atTop, ∀ ν ∈ Icc (d^(-α)/C₀) (C₀*d^(-β)),
      shellSubtractionActiveFrequency c /
        Real.sqrt ((c.mass*(d^(1-ρ)/C₀)) / (c.mass*(16*64*10^5))) < ν := by
  let H := shellSubtractionActiveFrequency c
  let C : ℝ := C₀ * (16*64*10^5)
  let K := C*(H*C₀)^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hm : 0 < c.mass := reached_prefix_mass_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    shell_impulse_eventual_rpow_le (A := K+1) (B := 1) (p := 2*α) (q := 1-ρ)
      hGap zero_lt_one] with d hd hPower ν hν
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hScaled : K * d^(2*α) < d^(1-ρ) := by
    apply lt_of_lt_of_le _ (by simpa only [one_mul] using hPower)
    exact mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hd₀ _)
  have hRoot : H*C₀*d^α < Real.sqrt (d^(1-ρ)/C) := by
    have hLeft₀ : 0 ≤ H*C₀*d^α := by positivity
    have hRight₀ : 0 ≤ d^(1-ρ)/C := by positivity
    apply (sq_lt_sq₀ hLeft₀ (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hRight₀, mul_pow, ← Real.rpow_mul_natCast hd₀.le]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm α (2 : ℝ)]
    apply (lt_div_iff₀ hC).mpr
    calc
      _ = K * d^(2*α) := by dsimp only [K]; ring
      _ < _ := hScaled
  have hCancel : (c.mass*(d^(1-ρ)/C₀)) / (c.mass*(16*64*10^5)) = d^(1-ρ)/C := by
    dsimp [C]
    field_simp
  have hDiv : H / Real.sqrt (d^(1-ρ)/C) < d^(-α)/C₀ := by
    have hs : 0 < Real.sqrt (d^(1-ρ)/C) := Real.sqrt_pos_of_pos (by positivity)
    rw [Real.rpow_neg hd₀.le]
    apply (div_lt_iff₀ hs).mpr
    have hdPower : 0 < d^α := Real.rpow_pos_of_pos hd₀ _
    calc
      H < Real.sqrt (d^(1-ρ)/C) / (d^α*C₀) :=
        (lt_div_iff₀ (mul_pos hdPower hC₀)).mpr
          (by convert hRoot using 1; ring)
      _ = _ := by field_simp
  rw [hCancel]
  exact hDiv.trans_le hν.1

theorem shell_subtraction_hard_separation (c : Constants) {C₁ C₀ : ℝ}
    (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in atTop, ∀ ν ∈ Ioi (impulseHardThreshold C₀ d),
      shellSubtractionActiveFrequency c /
        Real.sqrt ((c.mass*(d/C₁)) / (c.mass*(16*64*10^5))) < ν := by
  let H := shellSubtractionActiveFrequency c
  have hH : 0 ≤ H := zero_le_one.trans (le_max_left _ _)
  have hm : 0 < c.mass := reached_prefix_mass_pos
  filter_upwards [eventually_ge_atTop (C₁*(16*64*10^5)), eventually_ge_atTop (H*(40*C₀))]
    with d hd hAbove ν hν
  have hCancel : (c.mass*(d/C₁)) / (c.mass*(16*64*10^5)) = d/(C₁*(16*64*10^5)) := by
    field_simp
  rw [hCancel]
  have hRoot : 1 ≤ Real.sqrt (d/(C₁*(16*64*10^5))) :=
    Real.one_le_sqrt.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hd))
  exact ((div_le_self hH hRoot).trans ((le_div_iff₀ (by positivity : 0 < 40*C₀)).mpr hAbove)).trans_lt hν

end QG.Scalar.Dynamics.Radiation
