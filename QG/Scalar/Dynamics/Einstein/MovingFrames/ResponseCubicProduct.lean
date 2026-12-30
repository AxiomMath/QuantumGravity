import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubic

/-! Uniform cubic errors under composition of moving unitaries. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The outer unitary acts isometrically on the inner remainder, and its
expansions on the three inner coefficients give the product expansion. -/
theorem ScaleCubic.trans {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U V : ℕ → ℝ → Unitary H H} (h : ScaleCubic E s U) (g : ScaleCubic E s V) :
    ScaleCubic E s (fun n t => (U n t).trans (V n t)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.strong, g.strong] with n hU hV
    intro F v hF
    exact hV (hU hF)
  intro u hu
  obtain ⟨d, e, ha, hd, he, hInner⟩ := h.expand hu
  obtain ⟨d₀, e₀, ha₀, hd₀, he₀, hOuter₀⟩ := g.expand ha
  obtain ⟨d₁, e₁, ha₁, hd₁, he₁, hOuter₁⟩ := g.expand hd
  obtain ⟨d₂, e₂, ha₂, hd₂, he₂, hOuter₂⟩ := g.expand he
  have hTwo : ∀ᶠ n in atTop, ‖(2 : ℂ)‖ ≤ (s.L n)^1 := by
    simpa only [Complex.norm_ofNat, pow_one] using s.large.eventually_ge_atTop (2 : ℝ)
  have hTwice : ScalePolynomial E s (fun n => (2 : ℝ) • d₁ n) := by
    simp only [← Complex.coe_smul, Complex.ofReal_ofNat]
    exact hd₁.smul hTwo
  refine ⟨fun n => d₀ n + V n 0 (d n), fun n => e₀ n + (2 : ℝ) • d₁ n + V n 0 (e n),
    ha₀, hd₀.add ha₁, (he₀.add hTwice).add ha₂, ?_⟩
  obtain ⟨k, hInner⟩ := hInner
  obtain ⟨k₀, hOuter₀⟩ := hOuter₀
  obtain ⟨k₁, hOuter₁⟩ := hOuter₁
  obtain ⟨k₂, hOuter₂⟩ := hOuter₂
  obtain ⟨j, hd₂⟩ := hd₂.norm
  obtain ⟨j₁, he₁⟩ := he₁.norm
  obtain ⟨j₂, he₂⟩ := he₂.norm
  let K := k + k₀ + k₁ + k₂ + j + j₁ + j₂
  refine ⟨K+1, ?_⟩
  filter_upwards [hInner, hOuter₀, hOuter₁, hOuter₂, hd₂, he₁, he₂,
    s.large.eventually_ge_atTop (7 : ℝ)] with n hInner hOuter₀ hOuter₁ hOuter₂ hd₂ he₁ he₂ hL t ht
  let C := (s.L n)^K
  have hL₁ : 1 ≤ s.L n := (by norm_num : (1 : ℝ) ≤ 7).trans hL
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans hL₁) _
  have hPower {i : ℕ} (hi : i ≤ K) : (s.L n)^i ≤ C := pow_le_pow_right₀ hL₁ hi
  have hTime : |t| ≤ 1 := ht.trans (inv_le_one_of_one_le₀ hL₁)
  have hSquared : |t|^2 ≤ |t| := by
    rw [pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hTime
  have hCubed : |t|^3 ≤ |t|^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hTime
  let q := t^2/2
  have hq : |q| ≤ |t|^2 := by
    dsimp only [q]
    rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact half_le_self (sq_nonneg _)
  have hSmul (a : ℝ) (z : H.E) {A B : ℝ} (ha : |a| ≤ A) (hb : ‖z‖ ≤ B) :
      ‖a • z‖ ≤ A * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha hb (norm_nonneg _) ((abs_nonneg _).trans ha)
  let a := U n 0 (u n)
  let b := U n t (u n) - a - t • d n - q • e n
  let r₀ := V n t a - V n 0 a - t • d₀ n - q • e₀ n
  let r₁ := V n t (d n) - V n 0 (d n) - t • d₁ n - q • e₁ n
  let r₂ := V n t (e n) - V n 0 (e n) - t • d₂ n - q • e₂ n
  have hb : ‖V n t b‖ ≤ C * |t|^3 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (hInner t ht).trans (mul_le_mul_of_nonneg_right
      (hPower (by dsimp [K]; omega)) (by positivity))
  have hr₀ : ‖r₀‖ ≤ C * |t|^3 := (hOuter₀ t ht).trans
    (mul_le_mul_of_nonneg_right (hPower (by dsimp [K]; omega)) (by positivity))
  have hr₁ : ‖r₁‖ ≤ C * |t|^3 := (hOuter₁ t ht).trans
    (mul_le_mul_of_nonneg_right (hPower (by dsimp [K]; omega)) (by positivity))
  have hr₂ : ‖r₂‖ ≤ C * |t|^3 := (hOuter₂ t ht).trans
    (mul_le_mul_of_nonneg_right (hPower (by dsimp [K]; omega)) (by positivity))
  let p₁ := V n t (d n) - V n 0 (d n) - t • d₁ n
  let p₂ := V n t (e n) - V n 0 (e n)
  have h₁ : ‖p₁‖ ≤ 2 * C * |t|^2 := by
    have hEq : p₁ = r₁ + q • e₁ n := by dsimp only [p₁, r₁]; abel
    rw [hEq]
    have hNorm := hSmul q (e₁ n) hq (he₁.trans (hPower (by dsimp [K]; omega)))
    calc
      _ ≤ C * |t|^3 + |t|^2 * C := (norm_add_le _ _).trans (add_le_add hr₁ hNorm)
      _ ≤ C * |t|^2 + |t|^2 * C := add_le_add (mul_le_mul_of_nonneg_left hCubed hC) le_rfl
      _ = _ := by ring
  have h₂ : ‖p₂‖ ≤ 3 * C * |t| := by
    have hEq : p₂ = r₂ + t • d₂ n + q • e₂ n := by dsimp only [p₂, r₂]; abel
    rw [hEq]
    have hNorm₁ := hSmul t (d₂ n) le_rfl (hd₂.trans (hPower (by dsimp [K]; omega)))
    have hNorm₂ := hSmul q (e₂ n) (hq.trans hSquared)
      (he₂.trans (hPower (by dsimp [K]; omega)))
    calc
      _ ≤ C * |t|^3 + |t| * C + |t| * C := (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hr₂ hNorm₁)) hNorm₂)
      _ ≤ C * |t| + |t| * C + |t| * C := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (hCubed.trans hSquared) hC) le_rfl) le_rfl
      _ = _ := by ring
  have ht₁ := hSmul t p₁ le_rfl h₁
  have ht₂ := hSmul q p₂ hq h₂
  change ‖V n t (U n t (u n)) - V n 0 a - t • (d₀ n + V n 0 (d n)) -
    q • (e₀ n + (2 : ℝ) • d₁ n + V n 0 (e n))‖ ≤ _
  have hEq : V n t (U n t (u n)) - V n 0 a - t • (d₀ n + V n 0 (d n)) -
      q • (e₀ n + (2 : ℝ) • d₁ n + V n 0 (e n)) =
        V n t b + r₀ + t • p₁ + q • p₂ := by
    simp only [b, r₀, p₁, p₂, q, map_sub, map_real_smul (V n t) (V n t).continuous,
      smul_add, smul_sub, smul_smul]
    module
  rw [hEq]
  calc
    _ ≤ C * |t|^3 + C * |t|^3 + |t| * (2 * C * |t|^2) + |t|^2 * (3 * C * |t|) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hb hr₀)) ht₁)) ht₂)
    _ = 7 * C * |t|^3 := by ring
    _ ≤ _ := by
      rw [pow_succ' (s.L n) K, ← show C = (s.L n)^K from rfl]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hC) (by positivity)

end QG.Scalar.Fields
