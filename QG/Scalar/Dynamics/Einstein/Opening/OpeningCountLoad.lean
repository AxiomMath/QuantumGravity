import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! The fitted coherent count cutoff at the moving guard allowance. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem opening_joint_mean_le (c : Constants) {f : Amp} (hf : Amplitude f)
    (hfW : Amplitude (weightAmp (labelWeight 1) f)) :
    (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re ≤
      (c.hbar + 1) * normAmp (weightAmp (labelWeight 1) f)^2 := by
  let w (k : Space3) := c.hbar * ‖k‖ + 1
  have hH := c.quantum
  have hWeight (k : Space3) : 1 + ‖k‖ ≤ labelWeight 1 k := by
    simp only [labelWeight, pow_one]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hW := weightAmp_budget (w := w) hf (by dsimp only [w]; fun_prop) hfW
    (show 0 ≤ c.hbar + 1 by positivity) fun k => by
      rw [abs_of_nonneg (show 0 ≤ w k by dsimp only [w]; positivity),
        abs_of_nonneg (labelWeight_nonneg 1 k)]
      calc
        w k ≤ (c.hbar + 1) * (1 + ‖k‖) := by
          dsimp only [w]
          nlinarith only [hH.le, norm_nonneg k]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hWeight k) (by positivity)
  have hBare : normAmp f ≤ normAmp (weightAmp (labelWeight 1) f) := by
    apply normAmp_le_of_component_le hf hfW
    intro k i
    simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (labelWeight_nonneg 1 k)]
    exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one 1 k)
  calc
    _ ≤ |(pairAmp f (weightAmp w f)).re| := le_abs_self _
    _ ≤ ‖pairAmp f (weightAmp w f)‖ := Complex.abs_re_le_norm _
    _ ≤ normAmp f * normAmp (weightAmp w f) := pair_bound hf hW.1
    _ ≤ normAmp (weightAmp (labelWeight 1) f) *
        ((c.hbar + 1) * normAmp (weightAmp (labelWeight 1) f)) :=
      mul_le_mul hBare hW.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- A cutoff above the coherent joint mean fits the moving guard allowance,
including the ceiling and the extra count slot. -/
theorem MiddleInput.count_load {L b : ℕ → ℝ} {x : ℕ → Amp} (hx : MiddleInput b x)
    (c : Constants)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hbPos : ∀ n, 0 < b n)
    (hSlow : ∀ᶠ n in atTop, L n ^ (-1/100 : ℝ) ≤ b n ^ 2) :
    ∃ J > (0 : ℝ), ∀ᶠ n in atTop, ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 1) f) →
      normAmp (weightAmp (labelWeight 1) f) ≤ 2*normAmp (weightAmp (labelWeight 1) (x n)) →
      ∃ A : ℝ,
      L n ^ (-1/100 : ℝ) ≤ A ∧ A ≤ 1 ∧
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re +
        L n ^ (-1/100 : ℝ) ≤ A ∧
      ∀ d : ℝ, L n * b n ^ 2 / 2 ≤ d →
        ∀ {S : ℝ}, 1 ≤ S * b n ^ 2 →
        (⌈A * (L n)^2⌉₊ : ℝ) + 1 ≤ J * (S * d^2) := by
  obtain ⟨D₀, _, hEntry⟩ := hx.size 1
  let D := 2*D₀
  let K := (c.hbar + 1) * D^2 + 1
  have hH := c.quantum
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith only [show 0 ≤ (c.hbar + 1) * D^2 by positivity]
  have hA0 : Tendsto (fun n => K * b n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hb.pow 2).const_mul K
  refine ⟨4 * (K + 2), by positivity, ?_⟩
  filter_upwards [hEntry, hSlow, hL.eventually_ge_atTop (1 : ℝ),
    hA0.eventually_le_const zero_lt_one] with n hEntry hSlow hL1 hA1 f hf hfw hg
  have hSize : normAmp (weightAmp (labelWeight 1) f) ≤ D*b n :=
    hg.trans ((mul_le_mul_of_nonneg_left hEntry zero_le_two).trans_eq (mul_assoc _ _ _).symm)
  have hLp := zero_lt_one.trans_le hL1
  have hAp : 0 ≤ K * b n ^ 2 := mul_nonneg (zero_le_one.trans hK) (sq_nonneg _)
  refine ⟨K * b n ^ 2, hSlow.trans (le_mul_of_one_le_left (sq_nonneg _) hK), hA1, ?_, ?_⟩
  · calc
      _ ≤ (c.hbar + 1) * normAmp (weightAmp (labelWeight 1) f)^2 + b n ^ 2 :=
        add_le_add (opening_joint_mean_le c hf hfw) hSlow
      _ ≤ (c.hbar + 1) * (D * b n)^2 + b n ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize 2) (by positivity : 0 ≤ c.hbar + 1)) le_rfl
      _ = _ := by dsimp only [K]; ring
  · intro d hd S hStage
    have hOne : 1 ≤ (L n)^2 * b n ^ 2 := calc
      1 ≤ L n := hL1
      _ = L n ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ L n ^ ((-1/100 : ℝ) + 2) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = (L n)^2 * L n ^ (-1/100 : ℝ) := by
        rw [Real.rpow_add hLp, Real.rpow_two, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSlow (sq_nonneg _)
    have hS : 0 ≤ S := nonneg_of_mul_nonneg_left (zero_le_one.trans hStage) (pow_pos (hbPos n) _)
    have hLoad : (L n)^2 * b n ^ 2 ≤ 4 * (S * d^2) := calc
      _ ≤ (S * b n ^ 2) * ((L n)^2 * b n ^ 2) :=
        le_mul_of_one_le_left (by positivity) hStage
      _ = 4 * (S * (L n * b n ^ 2 / 2)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (div_nonneg (mul_nonneg hLp.le (pow_nonneg (hbPos n).le _)) (by norm_num)) hd 2) hS)
        (by norm_num)
    have hCeil := (Nat.ceil_lt_add_one (mul_nonneg hAp (sq_nonneg (L n)))).le
    calc
      _ ≤ (K * b n ^ 2) * (L n)^2 + 2 := by linarith only [hCeil]
      _ ≤ (K + 2) * ((L n)^2 * b n ^ 2) := by
        nlinarith only [mul_le_mul_of_nonneg_left hOne (show 0 ≤ (2 : ℝ) by norm_num)]
      _ ≤ (K + 2) * (4 * (S * d^2)) :=
        mul_le_mul_of_nonneg_left hLoad (by positivity)
      _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
