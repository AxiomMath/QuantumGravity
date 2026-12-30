import QG.Oscillator.Angular
import QG.Oscillator.Modulation
import QG.Oscillator.Recurrence
import QG.Oscillator.Decay
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The Hermite characteristic of a signed sequence. The same factorial
bound gives real analyticity and exponential decay by the momentum shift. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel

variable {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc 1)

private def charSummand (u : ℕ → ℝ) (k n : ℕ) (t : ℝ) : ℂ :=
  (Complex.I ^ k * (u n : ℂ)) * charTerm U n k t

def charSeries (u : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑' n, charSummand U u k n t

theorem charSeries_even (u : ℕ → ℝ) (k : ℕ) :
    charSeries U u (2*k) 0 = Complex.I ^ (2*k) *
      (((Nat.choose (2*k) k : ℝ) / 4^k : ℝ) : ℂ) *
      ((∑' n, u n * modeEigen k n : ℝ) : ℂ) := by
  rw [charSeries, Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [charSummand,charTerm_zero]
  have h := position_even U n k
  dsimp only at h
  rw [h]
  unfold modeEigen
  push_cast
  ring

theorem charSeries_odd (u : ℕ → ℝ) (k : ℕ) : charSeries U u (2*k+1) 0 = 0 := by
  apply HasSum.tsum_eq
  apply hasSum_zero.congr_fun
  intro n
  rw [charSummand,charTerm_zero]
  have h := position_odd U n k
  dsimp only at h
  rw [h, mul_zero]

private theorem times_norm_tsum {f : ℕ → ℂ} {g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, c * ‖f i‖ ≤ g i) :
    c * ‖∑' i, f i‖ ≤ ∑' i, g i := by
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hf.norm) hc).trans ?_
  rw [← tsum_mul_left]
  exact (hf.norm.mul_left _).tsum_le_tsum h hg

theorem charSeries_bounds {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ}
    (hs : Summable (fun n => |u n| * Real.exp (a * Real.sqrt n))) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧
      (∀ k t, HasDerivAt (charSeries U u k) (charSeries U u (k+1) t) t) ∧
      (∀ k t, ‖charSeries U u k t‖ ≤ B * R^k * (k.factorial : ℝ)) ∧
      (∀ (t : ℝ) (k : ℕ), |t|^k * ‖charSeries U u 0 t‖ ≤ B * R^k * (k.factorial : ℝ)) := by
  let A := fun n => |u n| * Real.exp (a * Real.sqrt n)
  let R := 4/a * Real.exp a
  let B := (∑' n, A n) * Real.exp a + 1
  have hb : 0 < B := by
    have : 0 ≤ ∑' n, A n := tsum_nonneg (fun _ => by dsimp [A]; positivity)
    dsimp [B]
    positivity
  let M (k n : ℕ) := A n * (Real.exp a * R^k * (k.factorial : ℝ))
  have hM (k : ℕ) : Summable (M k) := hs.mul_right _
  have hM' (k : ℕ) : ∑' n, M k n ≤ B * R^k * (k.factorial : ℝ) := by
    unfold M
    rw [tsum_mul_right, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (pow_nonneg (by dsimp [R]; positivity) _))
      (Nat.cast_nonneg _)
  have h₀ (k n : ℕ) : |u n| * (4 * Real.sqrt (n+k+1))^k ≤ M k n := by
    refine (mul_le_mul_of_nonneg_left (ladder_factorial ha k n) (abs_nonneg _)).trans_eq ?_
    dsimp [M,A,R]
    ring
  have h₁ (k n : ℕ) (t : ℝ) : ‖charSummand U u k n t‖ ≤ M k n := by
    simp only [charSummand,norm_mul, norm_pow, Complex.norm_I,one_pow,one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (charTerm_le U _ _ _) (abs_nonneg _)).trans (h₀ _ _)
  have h₂ (k : ℕ) (t : ℝ) : Summable (fun n => charSummand U u k n t) :=
    Summable.of_norm_bounded (hM k) fun n => h₁ k n t
  refine ⟨B,R,hb,by dsimp [R]; positivity, ?_, ?_, ?_⟩
  · intro k t
    refine hasDerivAt_tsum (g := charSummand U u k) (g' := charSummand U u (k+1))
      (hM (k+1)) (fun n y => ?_) (h₁ (k+1)) (h₂ k 0) t
    unfold charSummand
    convert (charTerm_deriv U n k y).const_mul (Complex.I^k * (u n : ℂ)) using 1
    rw [pow_succ]
    ring
  · intro k t
    refine (norm_tsum_le_tsum_norm (h₂ k t).norm).trans ?_
    exact ((h₂ k t).norm.tsum_le_tsum (fun n => h₁ k n t) (hM k)).trans (hM' k)
  · intro t k
    refine (times_norm_tsum (h₂ 0 t) (hM k) (pow_nonneg (abs_nonneg t) _) (fun n => ?_)).trans
      (hM' k)
    simp only [charSummand,norm_mul, pow_zero,one_mul,Complex.norm_real, Real.norm_eq_abs]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (charTerm_shift U n k t) (abs_nonneg _)).trans (h₀ _ _)

theorem exponential_of_factorial {f : ℝ → ℂ} {B R : ℝ} (hR : 0 < R)
    (hf : ∀ (t : ℝ) (k : ℕ), |t|^k * ‖f t‖ ≤ B * R^k * (k.factorial : ℝ)) (t : ℝ) :
    ‖f t‖ * Real.exp ((1/(2*R)) * |t|) ≤ B*2 := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((1/(2*R)) * |t|)).mul_left ‖f t‖
  rw [← Real.exp_eq_exp_ℝ] at hs
  have hg := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left B
  rw [show (1 - 1/2 : ℝ)⁻¹ = 2 by norm_num] at hg
  rw [← hs.tsum_eq, ← hg.tsum_eq]
  refine hs.summable.tsum_le_tsum (fun k => ?_) hg.summable
  calc
    _ = ((1/(2*R))^k / (k.factorial : ℝ)) * (|t|^k * ‖f t‖) := by rw [mul_pow]; ring
    _ ≤ ((1/(2*R))^k / (k.factorial : ℝ)) * (B * R^k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hf t k) (by positivity)
    _ = B * (1/2)^k := by
      rw [show 1/(2*R) = (1/2) / R by ring, div_pow]
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp

end QG.Oscillator
