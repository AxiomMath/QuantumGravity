import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourTests
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup

/-! Transfer the hit tests from the finite-count replacement to the original columns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert} {C : ℝ}

/-- The finite-count row estimate used for both the position and guard errors. -/
theorem newton_ray_row_error (hC : 0 ≤ C) (hidden : Hidden c visible K C)
    (D : NewtonLocalGroup c) {L : ℝ} (hL : 1 ≤ L) (hLarge : 192*(D.C+C) ≤ L) (d : ℝ) :
    let n := ⌈L^4⌉₊
    let T := newtonColourVisible c visible stage K d n
    let F := D.row n
    ∀ x w : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n w →
      ‖x - w‖ ≤ 8*(L^8)⁻¹ → ‖(F-T) x - (F-T) w‖ ≤ L⁻¹/8 := by
  intro n T F x w hx hw hClose
  have hL₀ := zero_lt_one.trans_le hL
  have hCount : finiteCount (base c) n (x - w) := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    change Q (x - w) = x - w
    rw [map_sub, show Q x = x from hx, show Q w = w from hw]
  have hVisible : ‖T (x - w)‖ ≤ C * ((n : ℝ) + 1) * ‖x - w‖ :=
    (visibleSum_count_bound c visible stage K (commonIndices c visible (128 * d)) n
      (C := C * ((n : ℝ) + 1)) (by positivity)
      (fun i hi => hidden.step i (Finset.mem_Ico.mp hi).1 n) hCount).2
  calc
    _ = ‖(F - T) (x - w)‖ := by rw [map_sub]
    _ ≤ ‖F (x - w)‖ + ‖T (x - w)‖ := norm_sub_le _ _
    _ ≤ (D.C+C)*((n : ℝ)+1)*‖x - w‖ := by
      rw [add_mul, add_mul]
      exact add_le_add (D.step n (x - w) hCount).2 hVisible
    _ ≤ (D.C+C)*(3*L^4)*(8*(L^8)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ceil_price (one_le_pow₀ hL))
        (add_nonneg D.nonneg hC)) hClose (norm_nonneg _) (by positivity [D.nonneg])
    _ = (192*(D.C+C)) * (L^4)⁻¹ / 8 := by field_simp; ring
    _ ≤ L^3 * (L^4)⁻¹ / 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hLarge.trans (le_self_pow₀ hL (by decide))) (by positivity)) (by norm_num)
    _ = L⁻¹/8 := by field_simp

/-- The three near tests on the simultaneous replacement imply the two
near tests on the unguarded input and difference row. -/
theorem newton_hit_perturb
    (hC : 0 ≤ C) (hidden : Hidden c visible K C) (pos : Position c first near)
    (D : NewtonLocalGroup c) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℝ, ∀ j ≥ first,
      let n := ⌈L^4⌉₊
      let T := newtonColourVisible c visible stage K d n
      let F := D.row n
      ∀ x w : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n w →
        ‖x - w‖ ≤ 8*(L^8)⁻¹ →
        ‖near j w - w‖ ≤ (L^8)⁻¹ →
        ‖near j (F w) - F w‖ ≤ (L^2)⁻¹ →
        ‖near j (T w) - T w‖ ≤ (L^2)⁻¹ →
        ‖near j x - x‖ ≤ (L^7)⁻¹ ∧
        ‖near j ((F - T) x) - (F - T) x‖ ≤ L⁻¹/2 := by
  filter_upwards [eventually_ge_atTop (17 : ℝ), eventually_ge_atTop (192*(D.C+C))]
    with L hL hLarge
  intro d j hj n T F x w hx hw hClose hNearW hNearF hNearT
  have hL₁ : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 17).trans hL
  have hL₀ := zero_lt_one.trans_le hL₁
  let A : Op completedHilbert := near j - 1
  have hApp (v : completedHilbert.E) : A v = near j v - v := by simp [A]
  have hNorm (v : completedHilbert.E) : ‖A v‖ ≤ 2*‖v‖ := by
    rw [hApp, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (pos.contract j hj _) le_rfl)
  have hMove (u v : completedHilbert.E) : ‖A u‖ ≤ 2*‖u-v‖ + ‖A v‖ := calc
    _ = ‖A (u-v) + A v‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖A (u-v)‖ + ‖A v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hNorm _) le_rfl
  have hNearZ : ‖A ((F - T) w)‖ ≤ 2*(L^2)⁻¹ := by
    rw [show (F - T) w = F w - T w from rfl, map_sub A, hApp (F w), hApp (T w), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hNearF hNearT)
  have hRow :
      ‖(F - T) x - (F - T) w‖ ≤ L⁻¹/8 :=
    newton_ray_row_error (stage := stage) hC hidden D hL₁ hLarge d x w hx hw hClose
  have hSmall : 2*(L^2)⁻¹ ≤ L⁻¹/4 := calc
    _ = (2*L⁻¹)*L⁻¹ := by rw [pow_two, mul_inv_rev, mul_assoc]
    _ ≤ (1/4 : ℝ)*L⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h8 : (8:ℝ) ≤ L := (by norm_num : (8:ℝ) ≤ 17).trans hL
      have hInv := inv_anti₀ (by norm_num : (0:ℝ) < 8) h8
      linarith only [hInv]
    _ = _ := by ring
  constructor
  · rw [← hApp]
    calc
      _ ≤ 2*‖x-w‖ + ‖A w‖ := hMove x w
      _ ≤ 17*(L^8)⁻¹ := by rw [hApp]; linarith only [hClose, hNearW]
      _ ≤ L*(L^8)⁻¹ := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by field_simp
  · rw [← hApp]
    have h := hMove ((F - T) x) ((F - T) w)
    linarith only [h, hRow, hNearZ, hSmall]

end QG.Scalar.Laboratory
