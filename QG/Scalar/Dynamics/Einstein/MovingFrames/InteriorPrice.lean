import QG.Scalar.Fields.Probes.Moments.ResponseLowInterior

/-! Vanishing residual price on the interior incident band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open private response_lowInterior_power from QG.Scalar.Fields.Probes.Moments.ResponseLowInterior

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- Any strictly negative power of the scale absorbs a subpower price. -/
theorem response_subpower_decay {L M : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hM : subpower atTop L M 0) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => M n * (L n) ^ (-p)) atTop (𝓝 0) := by
  have hHalf := half_pos hp
  apply squeeze_zero_norm' (a := fun n => (L n) ^ (-(p / 2))) _
    ((tendsto_rpow_neg_atTop hHalf).comp hL)
  filter_upwards [hL.eventually_gt_atTop 0, hM (p / 2) hHalf] with n hn hBound
  have hPow : 0 ≤ (L n) ^ (-p) := Real.rpow_nonneg hn.le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPow]
  calc
    _ ≤ (L n) ^ (p / 2) * (L n) ^ (-p) :=
      mul_le_mul_of_nonneg_right (by simpa only [zero_add] using hBound) hPow
    _ = _ := by rw [← Real.rpow_add hn, show p / 2 + -p = -(p / 2) by ring]

/-- On the interior band, a subpower slope price at order one and a
subpower divided-remainder price times `L` at order `3/2` give one vanishing
residual price at order `46/15` across both strength ranges. -/
theorem response_interior_price {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks)
    (D : ℝ → x.H.E → x.H.E)
    {L b M C : ℕ → ℝ} (hSmall : SmallSignal L b)
    (hM : subpower atTop L M 0) (hC : subpower atTop L C 0)
    (hM₀ : ∀ᶠ n in atTop, 0 ≤ M n) (hC₀ : ∀ᶠ n in atTop, 0 ≤ C n)
    (hFit : ∀ᶠ n in atTop, ∀ v : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc ((L n) ^ (2 / 3 : ℝ)) ((L n) ^ (9 / 10 : ℝ))) →
      (∀ y, Graph (x.F.energy.power 1) v y → ‖D (L n) v‖ ≤ C n * ‖y‖) ∧
      (b n ≠ 0 → |b n| * L n ≤ 1 → ∀ y : x.H.E, Graph (x.F.energy.power (3 / 2)) v y →
        ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ M n * L n * ‖y‖)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      ∀ v z : x.H.E,
        (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc ((L n) ^ (2 / 3 : ℝ)) ((L n) ^ (9 / 10 : ℝ))) →
        Graph (x.F.energy.power (46 / 15)) v z →
        ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖ := by
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let σ (n : ℕ) := M n * (L n) ^ (-(2 / 45) : ℝ)
  let τ (n : ℕ) := (2 + ‖k‖) * (L n) ^ (-(2 / 45) : ℝ) + C n * (L n) ^ (-(17 / 45) : ℝ)
  have hp : (0 : ℝ) < 2 / 45 := by norm_num
  have hσ : Tendsto σ atTop (𝓝 0) := response_subpower_decay hSmall.1 hM hp
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have hVal := ((tendsto_rpow_neg_atTop hp).comp hSmall.1).const_mul (2 + ‖k‖)
    have hSlope := response_subpower_decay hSmall.1 hC (show (0 : ℝ) < 17 / 45 by norm_num)
    simpa only [τ, Function.comp_def, mul_zero, zero_add] using hVal.add hSlope
  refine ⟨fun n => σ n + τ n, by simpa only [zero_add] using hσ.add hτ, ?_⟩
  have hLarge := hSmall.1.eventually_ge_atTop (1 : ℝ)
  have hNonzero : ∀ᶠ n in atTop, b n ≠ 0 := hSmall.2.eventually self_mem_nhdsWithin
  filter_upwards [hLarge, hNonzero, hM₀, hC₀, hFit] with n hLn hbn hMn hCn hFitn
  have hLn₀ := zero_le_one.trans hLn
  have hσ₀ : 0 ≤ σ n := mul_nonneg hMn (Real.rpow_nonneg hLn₀ _)
  have hτ₀ : 0 ≤ τ n := add_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg hLn₀ _)) (mul_nonneg hCn (Real.rpow_nonneg hLn₀ _))
  refine ⟨add_nonneg hσ₀ hτ₀, fun v z hBand hz => ?_⟩
  obtain ⟨hSlope, hSecond⟩ := hFitn v hBand
  by_cases hb : |b n| < 1 / L n
  · have hLp := zero_lt_one.trans_le hLn
    obtain ⟨y, hy, hY⟩ := response_lowInterior_power hLn (by norm_num : (3 / 2 : ℝ) ≤ 46 / 15)
      (hBand.mono fun _ hr => hr.1.le) hz
    refine (hSecond hbn ((le_div_iff₀ hLp).mp hb.le) y hy).trans ?_
    calc
      _ ≤ M n * L n * ((L n)^((2/3)*(3/2 - 46/15) : ℝ) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hY (mul_nonneg hMn hLn₀)
      _ = σ n * ‖z‖ := by
        rw [← mul_assoc, mul_assoc (M n)]
        nth_rw 1 [← Real.rpow_one (L n)]
        rw [← Real.rpow_add hLp]
        norm_num [σ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hτ₀) (norm_nonneg _)
  · have h := response_lowInterior_large_residual w e s D hLn (le_of_not_gt hb) hCn
      hBand hz hSlope
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hσ₀) (norm_nonneg _))

end QG.Scalar.Fields
