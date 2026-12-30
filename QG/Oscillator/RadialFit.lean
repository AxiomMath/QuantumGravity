import QG.Oscillator.Correct
import QG.Oscillator.ModeDensity
import QG.Oscillator.RadialSymbol

/-! Interpolate the desired occupation diagonal, including exact low
values, while the symbol has any prescribed zero jet and small disk norm. -/

noncomputable section
namespace QG.Oscillator
open Polynomial

structure RadialFit (g : ℕ → ℝ) (a S ε : ℝ) (l r : ℕ) (p : Polynomial ℝ) : Prop where
  jet : X ^ l ∣ p
  disk : diskSum S p ≤ ε
  exact_on : ∀ m ≤ r, modeValue p m = g m
  error : ∀ m, |modeValue p m - g m| ≤ ε * Real.exp (a * Real.sqrt m)

private theorem disk_geometric (l : ℕ) (s : Finset ℕ) {c : ℕ → ℝ} {S ε : ℝ} (he : 0 < ε)
    (hc : ∀ j, |c j| * (2*S)^(l+j) ≤ ε/2) : diskSum S (radialSeries l s c) ≤ ε := by
  rw [diskSum_radialSeries]
  have hsum := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (ε/2)
  rw [show ε/2 * (1 - 1/2)⁻¹ = ε by ring] at hsum
  refine le_trans (Finset.sum_le_sum ?_) ((hsum.summable.sum_le_tsum s
    (fun j _ => by positivity)).trans_eq hsum.tsum_eq)
  intro j _
  calc
    _ = |c j| * (2*S)^(l+j) * (1/2)^(l+j) := by
      rw [mul_assoc, ← mul_pow, show 2*S*(1/2) = S by ring]
    _ ≤ ε/2 * (1/2)^j := mul_le_mul (hc _)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _))
      (by positivity) (by positivity)

/-- The signed filter can have arbitrarily small symbol and arbitrarily
large vanishing order at the classical origin, even when g(0) = 1. -/
theorem radial_fit {g : ℕ → ℝ} {a S ε : ℝ} (ha : 0 < a) (hS : 1 ≤ S)
    (he : 0 < ε) (hg : Summable (fun m => g m * damp a m)) (l r : ℕ) :
    ∃ p, RadialFit g a S ε l r p := by
  have h₂ : 1 ≤ 2*S := by linarith
  have h₀ : 0 < 2*S := zero_lt_one.trans_le h₂
  obtain ⟨c,hc,hv,hx⟩ := dense_sequence_columns_exact
    (fun j m => modeEigen (l+j) m * damp a m) (fun j => (2*S)^(l+j))
    (fun _ => by positivity) (fun _ => modeEigen_summable ha _) (mode_columns_unique ha h₂ l)
    _ hg r (half_pos he)
  let p := radialSeries l c.support c
  have hval (m : ℕ) : modeValue p m * damp a m =
      ∑ j ∈ c.support, c j * (modeEigen (l+j) m * damp a m) := by
    rw [modeValue_radialSeries,Finset.sum_mul]
    simp only [mul_assoc]
  refine ⟨p,radialSeries_dvd _ _ _,disk_geometric _ _ he hc,fun m hm => ?_,fun m => ?_⟩
  · exact mul_right_cancel₀ (damp_pos a m).ne' ((hval m).trans (hx m hm))
  · have hb : |modeValue p m - g m| * damp a m ≤ ε/2 := by
      rw [← abs_of_pos (damp_pos a m), ← abs_mul, sub_mul, hval]
      exact hv m
    calc
      _ = |modeValue p m - g m| * damp a m * Real.exp (a * Real.sqrt m) := by
        rw [mul_assoc,damp_mul_exp,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (half_le_self he.le)) (Real.exp_nonneg _)

theorem radial_fit_bounded {g : ℕ → ℝ} (hg : ∀ m, |g m| ≤ 1) {a S ε : ℝ} (ha : 0 < a)
    (hS : 1 ≤ S) (he : 0 < ε) (l r : ℕ) : ∃ p, RadialFit g a S ε l r p := by
  apply radial_fit ha hS he _ l r
  refine Summable.of_norm_bounded (summable_damp ha) fun m => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (damp_pos _ _).le]
  exact mul_le_of_le_one_left (damp_pos _ _).le (hg m)

end QG.Oscillator
