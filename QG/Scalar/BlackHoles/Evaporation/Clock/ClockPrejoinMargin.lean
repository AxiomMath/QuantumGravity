import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinedPlateau
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative slack between the pre-merge conserved-price
frequency range and the literal packing plateau. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic (packingTaper_window scaledPackingTaper)

namespace QG.Scalar.Evaporation.ClockPrejoinMargin

/-- The three original frequency prices in Volume V before
combining the waves. The coefficient belongs to the fixed design. -/
def prejoinPrice (C : ℝ) (s : IdleLaw.Setting) : ℝ :=
  2 * r s.1 ^ (1 / 4 : ℝ) + spacing s + C * s.2.1 / Real.log s.2.1 ^ 2

/-- One dyadic threshold works over every admitted mass setting,
for a fixed nonnegative design coefficient. The lower endpoint
of the actual mass interval suffices for the margin. -/
theorem eventually_prejoinPrice_le (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j → 0.45 * r j ≤ s.2.1 →
      0 < reserve s ∧ prejoinPrice C s ≤ reserve s / 10 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hrq : Tendsto (fun j => r j ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hr
  have hrlo : Tendsto (fun j => (0.45 : ℝ) * r j) atTop atTop :=
    hr.const_mul_atTop (by norm_num)
  filter_upwards [(tendsto_atTop.1 hrq 100),
    (tendsto_atTop.1 hrlo (max (60 * Real.pi + 1) (Real.exp (max 1 (30 * C)))))]
    with j hj hjLo s hs hLo
  let a := s.2.1
  let l := Real.log a
  let p := r j ^ (1 / 4 : ℝ)
  have ha : 0 < a := (by unfold r; positivity : 0 < 0.45 * r j).trans_le hLo
  have hπ : 60 * Real.pi + 1 ≤ a := (le_max_left _ _).trans (hjLo.trans hLo)
  have hl : max 1 (30 * C) ≤ l :=
    (Real.le_log_iff_exp_le ha).mpr ((le_max_right _ _).trans (hjLo.trans hLo))
  have h1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le h1
  have hroot := Real.sqrt_pos.mpr hl₀
  have haroot := Real.sqrt_pos.mpr ha
  have hp : 100 ≤ p := hj
  have hpsq : p ^ 2 * p ^ 2 = r j := by
    dsimp only [p]
    rw [← pow_add, ← Real.rpow_mul_natCast (by unfold r; positivity)]
    norm_num
  have hsquare : 60 * p ≤ Real.sqrt a := by
    refine Real.le_sqrt_of_sq_le ?_
    have hk : 3600 ≤ (0.45 : ℝ) * p ^ 2 := by nlinarith [sq_nonneg (p - 100)]
    calc
      (60 * p) ^ 2 = 3600 * p ^ 2 := by ring
      _ ≤ ((0.45 : ℝ) * p ^ 2) * p ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = 0.45 * r j := by rw [mul_assoc, hpsq]
      _ ≤ a := hLo
  have hsqrt₁ : Real.sqrt l ≤ l := by
    apply (Real.sqrt_le_left hl₀.le).mpr
    calc l = l * 1 := (mul_one _).symm
      _ ≤ l * l := mul_le_mul_of_nonneg_left h1 hl₀.le
      _ = l ^ 2 := (pow_two _).symm
  have hsqrt₂ : Real.sqrt l ≤ Real.sqrt a :=
    Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos ha])
  have hlsq : l ≤ l ^ 2 := by nlinarith only [mul_nonneg hl₀.le (sub_nonneg.mpr h1)]
  have A : (2 * p) * Real.sqrt l ≤ a / 30 := by
    calc
      _ ≤ (2 * p) * Real.sqrt a := mul_le_mul_of_nonneg_left hsqrt₂ (by linarith only [hp])
      _ ≤ (Real.sqrt a / 30) * Real.sqrt a :=
        mul_le_mul_of_nonneg_right (by linarith only [hsquare]) haroot.le
      _ = _ := by rw [div_mul_eq_mul_div, Real.mul_self_sqrt ha.le]
  have B : spacing s * Real.sqrt l ≤ a / 30 := by
    change (2 * Real.pi / (a * l ^ 2)) * Real.sqrt l ≤ _
    calc
      _ = (2 * Real.pi / a) * (Real.sqrt l / l ^ 2) := by field_simp
      _ ≤ 2 * Real.pi / a := mul_le_of_le_one_right (by positivity)
        ((div_le_one (pow_pos hl₀ 2)).mpr (hsqrt₁.trans hlsq))
      _ ≤ _ := by
        apply (div_le_iff₀ ha).mpr
        have ha1 : 1 ≤ a := by linarith [Real.pi_pos, hπ]
        have ha30 : 2 * Real.pi ≤ a / 30 := by linarith only [hπ]
        exact ha30.trans (le_mul_of_one_le_right (by positivity) ha1)
  have D : (C * a / l ^ 2) * Real.sqrt l ≤ a / 30 := by
    calc
      _ ≤ (C * a / l ^ 2) * l := mul_le_mul_of_nonneg_left hsqrt₁ (by positivity)
      _ = C * a / l := by field_simp
      _ ≤ _ := by
        apply (div_le_iff₀ hl₀).mpr
        have hm : C ≤ l / 30 := by linarith only [(le_max_right 1 (30 * C)).trans hl]
        calc C * a ≤ (l / 30) * a := mul_le_mul_of_nonneg_right hm ha.le
          _ = _ := by ring
  refine ⟨div_pos ha hroot, ?_⟩
  change _ ≤ a / Real.sqrt l / 10
  rw [div_right_comm]
  apply (le_div_iff₀ hroot).mpr
  unfold prejoinPrice
  rw [hs]
  change (2 * p + spacing s + C * a / l ^ 2) * Real.sqrt l ≤ a / 10
  rw [add_mul, add_mul]
  linarith only [A, B, D]

/-- The actual taper is identically one on the resulting interior
frequency interval. This is a pointwise assertion before taking
any prefixes or integrating over the settings. -/
theorem taper_eq_one_of_deviation {s : IdleLaw.Setting} (hs : 0 < reserve s)
    {k : ℝ} (hk : |k - reserve s| ≤ reserve s / 10) :
    scaledPackingTaper s k = 1 := by
  apply packingTaper_window.2.2.1
  refine ⟨(le_div_iff₀ hs).mpr ?_, (div_le_iff₀ hs).mpr ?_⟩
  · linarith only [(abs_le.mp hk).1, hs]
  · linarith only [(abs_le.mp hk).2, hs]

open ClockAngularFourierLp
open private abs_smul_bound from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinedPlateau
open private norm_sq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp

/-- An approximate frequency ceiling pays the pre-merge taper cost in
the original Hilbert-valued norm. The reference is compared before
any change of the measured section or any trace over spectators. -/
theorem prejoin_taper_sq_le {K : Hilbert} {s : IdleLaw.Setting} (hs : 0 < reserve s)
    (u ref : Lp K.E 2 (volume : Measure ℝ))
    (hRef : ∀ᵐ k ∂volume, reserve s / 10 < |k - reserve s| → angular ref k = 0) :
    (∫ k, ‖(1 - scaledPackingTaper s k) • angular u k‖ ^ 2) ≤ ‖u - ref‖ ^ 2 := by
  rw [← angular.norm_map (u - ref), norm_sq]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((Lp.memLp (angular (u - ref))).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (angular u) (angular ref), hRef] with k hk href
  by_cases hc : |k - reserve s| ≤ reserve s / 10
  · simp [taper_eq_one_of_deviation hs hc]
  · rw [hk, Pi.sub_apply, href (lt_of_not_ge hc), sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (abs_smul_bound s hs (angular u) k) 2

end QG.Scalar.Evaporation.ClockPrejoinMargin
