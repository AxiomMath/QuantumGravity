import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform radial errors and a single increasing finite menu for the dated receipt. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Binding

/-- The finite menu is selected once at each radius, independently of the
observed interval and the angular mode. Its upper frequency edge must
stay below the Wick meeting threshold. -/
def receiptStage (R : ℝ) : ℕ := ⌊Real.log (max 1 R)⌋₊

theorem receiptStage_monotone : Monotone receiptStage := by
  intro R S hRS
  exact Nat.floor_mono
    (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max le_rfl hRS))

theorem receiptStage_top : Tendsto receiptStage atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  refine Real.tendsto_log_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [max_eq_right hR]

/-- A fixed collar allowance and the menu stage fit below every positive
power of the radius, uniformly over the complete angular list. -/
theorem receiptStage_subpower {p : ℝ} (hp : 0 < p) :
    ∀ᶠ R : ℝ in atTop, (receiptStage R : ℝ) + 101 ≤ R ^ p := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (isLittleO_log_rpow_atTop hp).bound (by norm_num : 0 < (1 / 2 : ℝ)),
    (tendsto_rpow_atTop hp).eventually_ge_atTop 202] with R hR hlog hlarge
  have hl : 0 ≤ Real.log R := Real.log_nonneg hR
  have hr : 0 ≤ R ^ p := Real.rpow_nonneg (zero_le_one.trans hR) _
  change ‖Real.log R‖ ≤ (1 / 2 : ℝ) * ‖R ^ p‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hr] at hlog
  have hfloor : (receiptStage R : ℝ) ≤ Real.log R := by
    unfold receiptStage
    rw [max_eq_right hR]
    exact Nat.floor_le hl
  linarith

/-- The edge budget required for the precursor separation. -/
theorem receiptStage_edge_eventually :
    ∀ᶠ R : ℝ in atTop, (receiptStage R : ℝ) + 101 ≤ R ^ (1 / 8 : ℝ) :=
  receiptStage_subpower (by norm_num)

def receiptDesign {F : Barrier} (menu : ℕ → Body.Span F) (R : ℝ) : Body.Span F :=
  menu (receiptStage R)

/-- If frequencies at stage `n` have uniformly vanishing relative and
absolute widths and at most quadratic time spacing, the chosen stage
makes the physical mesh vanish uniformly. -/
theorem receiptDesign_mesh {F : Barrier} (menu : ℕ → Body.Span F) {C : ℝ} (hC : 0 ≤ C)
    (hrel : ∀ n j, ((menu n).edges j).B - ((menu n).edges j).A ≤
      ((menu n).edges j).A / ((n : ℝ) + 100))
    (hsep : ∀ n j, ((menu n).g j).sep ≤ C * ((n : ℝ) + 100)^2) :
    ∀ δ > (0 : ℝ), ∀ᶠ R in atTop, ∀ j : Fin (receiptDesign menu R).n,
      let band := (receiptDesign menu R).edges j
      (band.B - band.A) / band.A < δ ∧ ((receiptDesign menu R).g j).sep / R^2 < δ := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [receiptStage_top.eventually_ge_atTop N,
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (C * 101^2 / δ),
    receiptStage_subpower (by norm_num : 0 < (1 / 2 : ℝ))] with R hRN hR hLarge hStage
  intro j
  let n := receiptStage R
  let band := (menu n).edges j
  change (band.B - band.A) / band.A < δ ∧ ((menu n).g j).sep / R^2 < δ
  have hpos : 0 < band.A := sub_pos.mpr band.inside.2
  have hn : (1 / δ : ℝ) < (n : ℝ) + 100 := by
    have h := Nat.cast_le (α := ℝ).mpr hRN
    linarith
  have hb : 1 / ((n : ℝ) + 100) < δ := by
    have hd : 1 < ((n : ℝ) + 100) * δ := (div_lt_iff₀ hδ).mp hn
    apply (div_lt_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hd
  constructor
  · exact ((div_le_iff₀ hpos).mpr (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hrel n j)).trans_lt hb
  · have hroot : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_monotone hR
    have hfloor : (n : ℝ) ≤ Real.sqrt R := by
      rw [Real.sqrt_eq_rpow]
      exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 101)).trans hStage
    have hsq : ((n : ℝ) + 100)^2 ≤ 101^2 * R := by
      calc
        _ ≤ (101 * Real.sqrt R)^2 := by
          gcongr
          linarith
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    apply (div_lt_iff₀ (by positivity)).mpr
    calc
      ((menu n).g j).sep ≤ C * ((n : ℝ) + 100)^2 := hsep n j
      _ ≤ (C * 101^2) * R := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hC
      _ < δ * R^2 := by
        have h := (div_lt_iff₀ hδ).mp hLarge
        nlinarith [mul_lt_mul_of_pos_right h (by linarith : 0 < R)]

end QG.Scalar.Binding
