import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubic

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- A bounded scalar curve acts on a column with the product coefficients
and a cubic remainder on the same strength window. -/
theorem ResponseCubic.smul {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {z : ℕ → ℝ → ℂ} {a b : ℕ → ℂ} {F : ℕ → ℝ → H.E} {d e : ℕ → H.E}
    (h : ResponseCubic s z a b) (g : ResponseCubic s F d e)
    (hz : ∀ n t, ‖z n t‖ ≤ 1)
    (ha : ∃ k : ℕ, ∀ᶠ n in atTop, ‖a n‖ ≤ (s.L n)^k)
    (hb : ∃ k : ℕ, ∀ᶠ n in atTop, ‖b n‖ ≤ (s.L n)^k)
    (hF : ScalePolynomial E s (fun n => F n 0))
    (hd : ScalePolynomial E s d) (he : ScalePolynomial E s e) :
    ∃ x y, ScalePolynomial E s x ∧ ScalePolynomial E s y ∧
      ResponseCubic s (fun n t => z n t • F n t) x y := by
  obtain ⟨kA, hA⟩ := ha
  obtain ⟨kB, hB⟩ := hb
  let x (n : ℕ) := z n 0 • d n + a n • F n 0
  let y (n : ℕ) := z n 0 • e n + ((2 : ℂ) * a n) • d n + b n • F n 0
  have hz₀ : ∀ᶠ n in atTop, ‖z n 0‖ ≤ (s.L n)^0 := by
    exact .of_forall fun n => by simpa only [pow_zero] using hz n 0
  have hTwoA : ∀ᶠ n in atTop, ‖(2 : ℂ) * a n‖ ≤ (s.L n)^(kA + 1) := by
    filter_upwards [hA, s.large.eventually_ge_atTop 2] with n hn hL
    have hPositive : 0 ≤ s.L n := (by norm_num : (0 : ℝ) ≤ 2).trans hL
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, pow_succ']
    exact mul_le_mul hL hn (norm_nonneg _) hPositive
  refine ⟨x, y, (hd.smul hz₀).add (hF.smul hA),
    ((he.smul hz₀).add (hd.smul hTwoA)).add (hF.smul hB), ?_⟩
  obtain ⟨kZ, hZ⟩ := h
  obtain ⟨kF, hColumn⟩ := g
  obtain ⟨k₀, hNorm₀⟩ := hF.norm
  obtain ⟨kD, hNormD⟩ := hd.norm
  obtain ⟨kE, hNormE⟩ := he.norm
  let k := kA + kB + kZ + kF + k₀ + kD + kE
  refine ⟨2*k+1, ?_⟩
  filter_upwards [hA, hB, hZ, hColumn, hNorm₀, hNormD, hNormE,
    s.large.eventually_ge_atTop 7] with n hA hB hZ hColumn hNorm₀ hNormD hNormE hL t ht
  have hBase : 1 ≤ s.L n := (by norm_num : (1 : ℝ) ≤ 7).trans hL
  have hT : |t| ≤ 1 := ht.trans ((inv_le_one₀ (zero_lt_one.trans_le hBase)).2 hBase)
  let D := (s.L n)^k
  have hLarger {i : ℕ} (hi : i ≤ k) : (s.L n)^i ≤ D := pow_le_pow_right₀ hBase hi
  have hD : 1 ≤ D := one_le_pow₀ hBase
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hAk : ‖a n‖ ≤ D := hA.trans (hLarger (by dsimp [k]; omega))
  have hBk : ‖b n‖ ≤ D := hB.trans (hLarger (by dsimp [k]; omega))
  have hF₀k : ‖F n 0‖ ≤ D := hNorm₀.trans (hLarger (by dsimp [k]; omega))
  have hDk : ‖d n‖ ≤ D := hNormD.trans (hLarger (by dsimp [k]; omega))
  have hEk : ‖e n‖ ≤ D := hNormE.trans (hLarger (by dsimp [k]; omega))
  let q : ℝ := t^2 / 2
  let rZ := z n t - z n 0 - t • a n - q • b n
  let rF := F n t - F n 0 - t • d n - q • e n
  let zDiff := z n t - z n 0
  let zLinear := zDiff - t • a n
  have hRz : ‖rZ‖ ≤ D * |t|^3 := (hZ t ht).trans
    (mul_le_mul_of_nonneg_right (hLarger (by dsimp [k]; omega)) (by positivity))
  have hRf : ‖rF‖ ≤ D * |t|^3 := (hColumn t ht).trans
    (mul_le_mul_of_nonneg_right (hLarger (by dsimp [k]; omega)) (by positivity))
  have hQ : |q| ≤ |t|^2 := by
    dsimp only [q]
    rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_self (by positivity) (by norm_num)
  have hT3 : |t|^3 ≤ |t|^2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hT
  have hT2 : |t|^2 ≤ |t| := by
    rw [pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hT
  have hLinear : ‖zLinear‖ ≤ 2 * D * |t|^2 := by
    have hId : zLinear = rZ + q • b n := (sub_add_cancel _ _).symm
    rw [hId]
    calc
      ‖rZ + q • b n‖ ≤ ‖rZ‖ + |q| * ‖b n‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le rZ (q • b n)
      _ ≤ D * |t|^2 + |t|^2 * D := by
        exact add_le_add (hRz.trans (mul_le_mul_of_nonneg_left hT3 hD₀))
          (mul_le_mul hQ hBk (norm_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have hDiff : ‖zDiff‖ ≤ 3 * D * |t| := by
    have hId : zDiff = zLinear + t • a n := (sub_add_cancel _ _).symm
    rw [hId]
    calc
      ‖zLinear + t • a n‖ ≤ ‖zLinear‖ + |t| * ‖a n‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le zLinear (t • a n)
      _ ≤ 2 * D * |t| + |t| * D := by
        exact add_le_add (hLinear.trans (mul_le_mul_of_nonneg_left hT2 (by positivity)))
          (mul_le_mul_of_nonneg_left hAk (abs_nonneg _))
      _ = _ := by ring
  have hRemainder :
      z n t • F n t - z n 0 • F n 0 - t • x n - q • y n =
        z n t • rF + rZ • F n 0 + t • (zLinear • d n) + q • (zDiff • e n) := by
    dsimp only [x, y, rF, rZ, zLinear, zDiff, q]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    module
  have hTermF : ‖z n t • rF‖ ≤ D * |t|^3 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz n t)).trans hRf
  have hTermZ : ‖rZ • F n 0‖ ≤ D^2 * |t|^3 := by
    rw [norm_smul]
    exact (mul_le_mul hRz hF₀k (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hTermLinear : ‖t • (zLinear • d n)‖ ≤ 2 * D^2 * |t|^3 := by
    rw [norm_smul, Real.norm_eq_abs, norm_smul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hLinear hDk (norm_nonneg _)
      (by positivity)) (abs_nonneg _)).trans_eq (by ring)
  have hTermDiff : ‖q • (zDiff • e n)‖ ≤ 3 * D^2 * |t|^3 := by
    rw [norm_smul, Real.norm_eq_abs, norm_smul]
    exact (mul_le_mul hQ (mul_le_mul hDiff hEk (norm_nonneg _) (by positivity))
      (by positivity) (sq_nonneg _)).trans_eq (by ring)
  have hDsq : D ≤ D^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left hD₀ hD
  have hScale : 7 * D^2 ≤ (s.L n)^(2*k+1) := by
    dsimp only [D]
    rw [pow_add (s.L n) (2*k) 1, pow_one, Nat.mul_comm 2 k, pow_mul]
    exact (mul_le_mul_of_nonneg_right hL (sq_nonneg _)).trans_eq (mul_comm _ _)
  change ‖z n t • F n t - z n 0 • F n 0 - t • x n - q • y n‖ ≤ _
  rw [hRemainder]
  calc
    _ ≤ ‖z n t • rF‖ + ‖rZ • F n 0‖ + ‖t • (zLinear • d n)‖ + ‖q • (zDiff • e n)‖ := by
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ D^2 * |t|^3 + D^2 * |t|^3 + 2 * D^2 * |t|^3 + 3 * D^2 * |t|^3 := by
      exact add_le_add (add_le_add (add_le_add
        (hTermF.trans (mul_le_mul_of_nonneg_right hDsq (by positivity))) hTermZ)
        hTermLinear) hTermDiff
    _ = (7 * D^2) * |t|^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (by positivity)

end QG.Scalar.Fields
