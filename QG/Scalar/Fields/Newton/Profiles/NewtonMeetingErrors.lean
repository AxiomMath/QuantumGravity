import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayErrors

/-! The three Newton colour errors for two raw rows that agree on the replacement. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_project)
open QG.Scalar.Laboratory (newtonColourVisible)
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
open private ray_guard_error from QG.Scalar.Laboratory.Newton.Localizers.NewtonRayErrors

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Agreement and exact guard action on the same finite-count replacement
supply the right guard, raw row comparison, and left guard on the original input. -/
theorem newton_meeting_errors {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert} {C : ℝ}
    (hC : 0 ≤ C) (hidden : Hidden c visible K C) (pos : Position c first near)
    (raw : Raw c visible first stage K H C) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℝ) (j j' : ℕ), first ≤ j → first ≤ j' →
      let n := ⌈L^4⌉₊
      let T := newtonColourVisible c visible stage K d n
      let F := H n j'
      let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
      let M := middle c visible stage j
      ∀ x w : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n w →
        ‖x - w‖ ≤ 8*(L^7)⁻¹ → H n j w = F w →
        P w = w → M w = w →
        P (F w) = F w → M (F w) = F w →
        P (T w) = T w → M (T w) = T w →
        let y := (F - T) x
        ‖near j x - x‖ ≤ (L^7)⁻¹ →
        ‖near j y - y‖ ≤ L⁻¹/2 →
        ‖M (near j (P x)) - x‖ ≤ (L^6)⁻¹ ∧
          ‖H n j x - F x‖ ≤ L⁻¹ ∧ ‖P (near j (M y)) - y‖ ≤ L⁻¹ := by
  filter_upwards [eventually_ge_atTop (33 : ℝ), eventually_ge_atTop (384*C)]
    with L hL hLarge
  intro d j j' hj hj' n T F P M x w hx hw hClose hAgree hPw hMw hPF hMF hPT hMT y hNearX hNearY
  have hL₁ : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 33).trans hL
  have hL₀ := zero_lt_one.trans_le hL₁
  let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  have hP (z : completedHilbert.E) : ‖P z‖ ≤ ‖z‖ :=
    (fromSpectral (A.spectral completedSectors)).contract (measurableSet_singleton 1) z
  have hProject := middle_project c visible stage j
  have hMProj : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hM (z : completedHilbert.E) : ‖M z‖ ≤ ‖z‖ :=
    (M.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hMProj.norm_le)
  have hCount : finiteCount (base c) n (x - w) := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    change Q (x - w) = x - w
    rw [map_sub, show Q x = x from hx, show Q w = w from hw]
  let cost := C * ((n : ℝ) + 1) * ‖x - w‖
  have hRaw : ‖H n j (x - w)‖ ≤ cost := (raw.step j hj n (x - w) hCount).2
  have hF : ‖F (x - w)‖ ≤ cost := (raw.step j' hj' n (x - w) hCount).2
  have hVisible : ‖T (x - w)‖ ≤ cost :=
    (visibleSum_count_bound c visible stage K (commonIndices c visible (128 * d)) n
      (C := C * ((n : ℝ) + 1)) (by positivity)
      (fun i hi => hidden.step i (Finset.mem_Ico.mp hi).1 n) hCount).2
  have hCost : cost + cost ≤ L⁻¹/8 := calc
    _ = (2*C)*((n : ℝ)+1)*‖x-w‖ := by dsimp only [cost]; ring
    _ ≤ (2*C)*(3*L^4)*(8*(L^7)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ceil_price (one_le_pow₀ hL₁))
        (by positivity)) hClose (norm_nonneg _) (by positivity)
    _ = (384*C) * (L^3)⁻¹ / 8 := by field_simp; ring
    _ ≤ L^2 * (L^3)⁻¹ / 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hLarge.trans (le_self_pow₀ hL₁ (by decide))) (by positivity)) (by norm_num)
    _ = L⁻¹/8 := by field_simp
  let z := (F - T) w
  have hPz : P z = z := by simp only [z, sub_apply, map_sub, hPF, hPT]
  have hMz : M z = z := by simp only [z, sub_apply, map_sub, hMF, hMT]
  have hRow : ‖y - z‖ ≤ L⁻¹/8 := calc
    _ = ‖(F - T) (x - w)‖ := by dsimp only [y, z]; rw [map_sub]
    _ ≤ ‖F (x - w)‖ + ‖T (x - w)‖ := norm_sub_le _ _
    _ ≤ cost + cost := add_le_add hF hVisible
    _ ≤ _ := hCost
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 4*‖x-w‖ + ‖near j x - x‖ := ray_guard_error P M (near j) hP hM (pos.contract j hj) hPw hMw
      _ ≤ 33*(L^7)⁻¹ := by linarith only [hClose, hNearX]
      _ ≤ L*(L^7)⁻¹ := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = (L^6)⁻¹ := by field_simp
  · have hDifference : H n j x - F x = H n j (x - w) - F (x - w) := by
      simp only [map_sub, hAgree]
      abel
    calc
      _ = ‖H n j (x - w) - F (x - w)‖ := by rw [hDifference]
      _ ≤ ‖H n j (x - w)‖ + ‖F (x - w)‖ := norm_sub_le _ _
      _ ≤ cost + cost := add_le_add hRaw hF
      _ ≤ L⁻¹/8 := hCost
      _ ≤ L⁻¹ := by linarith only [inv_nonneg.mpr hL₀.le]
  · calc
      _ ≤ 4*‖y-z‖ + ‖near j y - y‖ := ray_guard_error M P (near j) hM hP (pos.contract j hj) hMz hPz
      _ ≤ L⁻¹ := by linarith only [hRow, hNearY]

end QG.Scalar.Fields
