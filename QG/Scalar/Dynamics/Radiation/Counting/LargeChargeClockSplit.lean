import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeSmall
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeBroad

/-! The two incident caps and the same fitted centre on the selected clock branch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- Apply the two dyadic prices along a single sequence whose clock branch
may change infinitely often. Only the resulting RMS estimate uses the
leading return-wave centre. -/
theorem largeCharge_of_small_and_broad (w : Field x) (d : History) (r : Amp)
    {L b smallPrice broadPrice tailPrice : ℕ → ℝ} {C : ℕ → Four}
    (small : ℕ → Prop) [DecidablePred small]
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop atTop)
    (hSmallPrice : Tendsto smallPrice atTop (𝓝 0))
    (hBroadPrice : Tendsto broadPrice atTop (𝓝 0))
    (hTailPrice : Tendsto tailPrice atTop (𝓝 0))
    (hCentre : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)))
    (hSmall : ∀ᶠ n in atTop, 0 ≤ smallPrice n ∧ (small n → ∀ j : ℕ,
      (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v : x.H.E,
      (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧ 1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(9/10 : ℝ)) →
      CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
        ((L n*b n^4)*smallPrice n*((2 : ℝ)^j)^(3/2 : ℝ)*‖v‖)))
    (hBroad : ∀ᶠ n in atTop, 0 ≤ broadPrice n ∧ (¬small n → ∀ j : ℕ,
      (2 : ℝ)^j ≤ (L n)^(41/100 : ℝ) → ∀ v : x.H.E,
      (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧ 1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(41/100 : ℝ)) →
      CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
        ((L n*b n^4)*broadPrice n*((2 : ℝ)^j)^(3/2 : ℝ)*‖v‖)))
    (hTail : let cap (n : ℕ) := if small n then (L n)^(9/10 : ℝ) else (L n)^(41/100 : ℝ)
      ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (x.F.energy.power (5/3)) v z →
      ∃ y, Graph x.D.energy.operator (exitRun w d (L n) (b n)
        (x.F.scaling (L n) (x.F.energy.P (Ioi (cap n-1)) v))) y ∧
          ‖y‖ ≤ (L n*b n^4)*tailPrice n*‖z‖)
    {v : x.H.E} (hv : v ∈ (x.F.energy.power (5/3)).domain) :
    LargeCharge w d r L b v := by
  let cap (n : ℕ) := if small n then (L n)^(9/10 : ℝ) else (L n)^(41/100 : ℝ)
  let price (n : ℕ) := smallPrice n + broadPrice n
  have hA : ∀ᶠ n in atTop, 0 < L n*b n^4 := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0), hs.eventually (eventually_ge_atTop 1)]
      with n hLn hsn
    have hb : b n ≠ 0 := by
      intro hb
      simp only [countScale, hb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hsn
      linarith
    exact mul_pos hLn (pow_pos (abs_pos.mpr hb) 4 |>.trans_eq (by rw [← abs_pow, abs_of_nonneg (by positivity)]))
  have hCap : Tendsto cap atTop atTop := by
    have h₁ : Tendsto (fun n => (L n)^(9/10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : 0 < (9/10 : ℝ))).comp hL
    have h₂ : Tendsto (fun n => (L n)^(41/100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : 0 < (41/100 : ℝ))).comp hL
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [h₁.eventually (eventually_ge_atTop a), h₂.eventually (eventually_ge_atTop a)] with n h₁n h₂n
    dsimp only [cap]
    split_ifs <;> assumption
  have hp : Tendsto price atTop (𝓝 0) := by simpa only [add_zero] using hSmallPrice.add hBroadPrice
  apply largeCharge_of_dyadic_and_tail w d r hA hCap hp hTailPrice hCentre ?_ hTail hv
  filter_upwards [hA,hSmall,hBroad] with n han hsmall hbroad
  refine ⟨add_nonneg hsmall.1 hbroad.1, fun j hj u hu => ?_⟩
  dsimp only
  rw [smul_smul,mul_inv_cancel₀ han.ne',one_smul]
  by_cases h : small n
  · simp only [cap,h,ite_true] at hj hu
    apply (hsmall.2 h j hj u hu).mono
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbroad.1) han.le) (by positivity))
      (norm_nonneg _)
  · simp only [cap,h,ite_false] at hj hu
    apply (hbroad.2 h j hj u hu).mono
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsmall.1) han.le) (by positivity))
      (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
