import Mathlib.Analysis.Complex.Exponential

/-! Pointwise estimates for powers clipped below and above in the count variable. -/

noncomputable section
namespace QG.Scalar.Scattering

private def radialClipBase (K L i : ℕ) : ℝ :=
  (↑(1 + max K (min L i) : ℕ) : ℝ)

private def radialClipDecay (i j : ℕ) : ℝ :=
  Real.exp (-|(i : ℝ)-j|/2)

private def radialClipMajorant (r : ℕ) : ℝ :=
  r * ((2 : ℝ)^(r+1) * (r+1).factorial * Real.exp (1/2))

private theorem radialClip_exp_absorb (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x * (1+x)^r * Real.exp (-x) ≤
      ((2 : ℝ)^(r+1) * (r+1).factorial * Real.exp (1/2)) * Real.exp (-x/2) := by
  let t := (1+x)/2
  have ht : 0 ≤ t := by unfold t; positivity
  have hfac : 0 < ((r+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r+1)
  have hexp := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp t ht (r+1))
  calc
    _ ≤ (1+x)^(r+1) * Real.exp (-x) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.exp_pos _).le
    _ = (2 : ℝ)^(r+1) * t^(r+1) * Real.exp (-x) := by
      rw [← mul_pow, show 2*t = 1+x by unfold t; ring]
    _ ≤ (2 : ℝ)^(r+1) * (Real.exp t * (r+1).factorial) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.exp_pos _).le
    _ = (2 : ℝ)^(r+1) * (r+1).factorial * (Real.exp t * Real.exp (-x)) := by ring
    _ = _ := by
      rw [← Real.exp_add, show t + -x = 1/2 + -x/2 by unfold t; ring, Real.exp_add]
      ring

private theorem radialClipBase_nonexpansive (K L i j : ℕ) :
    |radialClipBase K L j - radialClipBase K L i| ≤ |(i:ℝ)-j| := by
  simp only [radialClipBase, Nat.cast_add, Nat.cast_one, Nat.cast_max, Nat.cast_min,
    add_sub_add_left_eq_sub]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min (L:ℝ) j - min (L:ℝ) i))]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg ((j:ℝ)-i)), abs_sub_comm (j:ℝ) i]

private theorem radialClip_uncapped_le (K L i j : ℕ) (hL : ¬ (L ≤ i ∧ L ≤ j)) :
    (↑(1 + max K i : ℕ) : ℝ) ≤ radialClipBase K L i + |(i:ℝ)-j| := by
  let d : ℝ := |(i:ℝ)-j|
  have hd : 0 ≤ d := abs_nonneg _
  have hshift : (i : ℝ) ≤ min (L:ℝ) i + d := by
    by_cases hi : i ≤ L
    · have h : (i:ℝ) ≤ L := by exact_mod_cast hi
      rw [min_eq_right h]
      exact le_add_of_nonneg_right hd
    · have hj : j ≤ L := by omega
      have h : (L:ℝ) ≤ i := by exact_mod_cast (by omega : L ≤ i)
      have h' : (j:ℝ) ≤ L := by exact_mod_cast hj
      rw [min_eq_left h]
      exact (sub_le_iff_le_add.mp (le_abs_self ((i:ℝ)-j))).trans
        (by linarith only [h'])
  simp only [radialClipBase, Nat.cast_add, Nat.cast_one, Nat.cast_max, Nat.cast_min]
  change 1 + max (K:ℝ) i ≤ (1 + max (K:ℝ) (min (L:ℝ) i)) + d
  rw [add_assoc]
  exact add_le_add_right (max_le
    ((le_max_left _ _).trans (le_add_of_nonneg_right hd))
    (hshift.trans (add_le_add_left (le_max_right _ _) _))) _

set_option maxHeartbeats 900000 in
private theorem radialClip_pointwise (r K L i j : ℕ) :
    |radialClipBase K L j ^ r - radialClipBase K L i ^ r| *
        (↑(1 + max K i : ℕ) : ℝ) * Real.exp (-|(i:ℝ)-j|) ≤
      radialClipMajorant r * radialClipDecay i j * radialClipBase K L i ^ r := by
  cases r with
  | zero => simp [radialClipMajorant]
  | succ n =>
    let X := radialClipBase K L i
    let Y := radialClipBase K L j
    let d := |(i:ℝ)-j|
    let V : ℝ := (↑(1 + max K i : ℕ) : ℝ)
    have hX : 1 ≤ X := by simp [X, radialClipBase]
    have hY : 1 ≤ Y := by simp [Y, radialClipBase]
    have hX₀ := zero_le_one.trans hX
    have hY₀ := zero_le_one.trans hY
    have hd : 0 ≤ d := abs_nonneg _
    change |Y^(n+1) - X^(n+1)| * V * Real.exp (-d) ≤ _
    by_cases hL : L ≤ i ∧ L ≤ j
    · have he : Y = X := by
        simp only [X, Y, radialClipBase, min_eq_left hL.1, min_eq_left hL.2]
      rw [he, sub_self, abs_zero, zero_mul, zero_mul]
      unfold radialClipMajorant radialClipDecay
      positivity
    · have hdelta : |Y-X| ≤ d := radialClipBase_nonexpansive K L i j
      have hXY : X+d ≤ X*(1+d) := by
        nlinarith only [mul_le_mul_of_nonneg_right hX hd]
      have hV : V ≤ X*(1+d) := (radialClip_uncapped_le K L i j hL).trans hXY
      have hmax : max |Y| |X| ≤ X*(1+d) := by
        rw [abs_of_nonneg hX₀, abs_of_nonneg hY₀]
        apply max_le
        · exact ((sub_le_iff_le_add.mp ((le_abs_self (Y-X)).trans hdelta)).trans
            (by linarith only [hXY]))
        · exact (le_add_of_nonneg_right hd).trans hXY
      have hpow : |Y^(n+1) - X^(n+1)| ≤ d * (↑(n+1) : ℝ) * (X*(1+d))^n := by
        refine (abs_pow_sub_pow_le (a := Y) (b := X) (n := n+1)).trans ?_
        rw [Nat.add_sub_cancel]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hdelta (by positivity))
          (pow_le_pow_left₀ ((abs_nonneg Y).trans (le_max_left _ _)) hmax n)
          (by positivity) (by positivity)
      calc
        _ ≤ (d * (↑(n+1) : ℝ) * (X*(1+d))^n) * (X*(1+d)) * Real.exp (-d) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hpow hV (by positivity [V]) (by positivity)) (Real.exp_pos _).le
        _ = ((↑(n+1) : ℝ) * X^(n+1)) * (d * (1+d)^(n+1) * Real.exp (-d)) := by
          rw [mul_pow]
          simp only [pow_succ]
          ring
        _ ≤ ((↑(n+1) : ℝ) * X^(n+1)) *
            (((2 : ℝ)^(n+1+1) * (n+1+1).factorial * Real.exp (1/2)) * Real.exp (-d/2)) :=
          mul_le_mul_of_nonneg_left (radialClip_exp_absorb (n+1) hd) (by positivity)
        _ = _ := by
          dsimp only [radialClipMajorant, radialClipDecay, X, d]
          ring

end QG.Scalar.Scattering
