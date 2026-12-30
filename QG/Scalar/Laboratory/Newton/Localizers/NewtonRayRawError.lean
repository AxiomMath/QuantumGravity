import QG.Scalar.Integration.LocalTests.RegisteredRawColours
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup

/-! The raw row comparison on the original input. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Equality on the replacement controls the raw row error on the original
input, uniformly over stages and finite-count inputs satisfying the distance bound. -/
theorem newton_ray_raw_error {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : ℕ → ℕ → Op completedHilbert} {C : ℝ}
    (hC : 0 ≤ C) (raw : Raw c visible first stage K H C) (D : NewtonLocalGroup c) :
    ∀ᶠ L : ℝ in atTop, ∀ j ≥ first,
      let n := ⌈L^4⌉₊
      ∀ x w : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n w →
        ‖x - w‖ ≤ 8*(L^8)⁻¹ → H n j w = D.row n w →
        ‖H n j x - D.row n x‖ ≤ L⁻¹ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (24*(C+D.C))]
    with L hL hLarge
  intro j hj n x w hx hw hClose hAgree
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hCount : finiteCount (base c) n (x - w) := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    change Q (x - w) = x - w
    rw [map_sub, show Q x = x from hx, show Q w = w from hw]
  have hDifference : H n j x - D.row n x = H n j (x - w) - D.row n (x - w) := by
    simp only [map_sub, hAgree]
    abel
  have hNonneg := add_nonneg hC D.nonneg
  calc
    _ = ‖H n j (x - w) - D.row n (x - w)‖ := by rw [hDifference]
    _ ≤ ‖H n j (x - w)‖ + ‖D.row n (x - w)‖ := norm_sub_le _ _
    _ ≤ (C+D.C)*((n : ℝ)+1)*‖x - w‖ := by
      rw [add_mul, add_mul]
      exact add_le_add (raw.step j hj n (x - w) hCount).2 (D.step n (x - w) hCount).2
    _ ≤ (C+D.C)*(3*L^4)*(8*(L^8)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ceil_price (one_le_pow₀ hL)) hNonneg)
        hClose (norm_nonneg _) (by positivity)
    _ = (24*(C+D.C))*(L^4)⁻¹ := by field_simp; ring
    _ ≤ L^3*(L^4)⁻¹ :=
      mul_le_mul_of_nonneg_right (hLarge.trans (le_self_pow₀ hL (by decide))) (by positivity)
    _ = L⁻¹ := by field_simp

end QG.Scalar.Laboratory
