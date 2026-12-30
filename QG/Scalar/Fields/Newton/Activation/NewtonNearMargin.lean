import QG.Scalar.Fields.Newton.Spin.NewtonWickMargin

/-! The lower-edge Taylor margin on the full near-shell energy interval. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private edge_budget from QG.Scalar.Fields.Newton.Spin.NewtonWickMargin
open private pathExport_label_energy pathExport_norm_scaled from QG.Scalar.Laboratory.Paths.PathExportInverse

set_option autoImplicit false
set_option maxRecDepth 8192

private theorem near_shell_strong {c : Constants} {a L r : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hr : 0 < r) {f : Amp}
    (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a) / 4)
    (hNear : c.mass*a*r / 4 ≤ L * normAmp (toEnergy c f)^2)
    (hUpper : L * normAmp (toEnergy c f)^2 ≤ 2 * (c.mass*a) * r) :
    Amplitude (newtonShellLabel f L r) ∧ X 2 (toEnergy c (newtonShellLabel f L r)) ∧
      xNorm 2 (toEnergy c (newtonShellLabel f L r)) ≤ 3 * Real.sqrt (c.mass*a) := by
  let q := L / r
  let y := toEnergy c f
  let z := toEnergy c (newtonShellLabel f L r)
  have hq : 0 < q := div_pos hL hr
  have hma : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hyA := amplitude_norm_of_X hy
  have hNormSq : normAmp y ^ 2 ≤ (c.mass * a) / 16 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hyA.2.trans hY) 2
    rwa [div_pow, Real.sq_sqrt hma.le, show (4 : ℝ)^2 = 16 by norm_num] at h
  have hLo : (c.mass * a) / 4 ≤ q * normAmp y ^ 2 := by
    dsimp only [q, y]
    rw [div_mul_eq_mul_div L, le_div_iff₀ hr]
    simpa only [div_mul_eq_mul_div] using hNear
  have hHi : q * normAmp y ^ 2 ≤ 2 * (c.mass * a) := by
    dsimp only [q, y]
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    exact hUpper
  have hq₁ : 1 ≤ q := by
    by_contra! hq₁
    have hle := mul_le_of_le_one_left (sq_nonneg (normAmp y)) hq₁.le
    linarith only [hLo, hNormSq, hle, hma]
  obtain ⟨hShell, hzA, hzSq⟩ := newton_shell_label_spec hL hr hf hyA.1
  have hzNorm : normAmp z ≤ 2 * Real.sqrt (c.mass * a) := by
    apply (sq_le_sq₀ (show 0 ≤ normAmp z from Real.sqrt_nonneg _) (by positivity)).mp
    change normAmp z ^ 2 = q * normAmp y ^ 2 at hzSq
    rw [hzSq, mul_pow, Real.sq_sqrt hma.le]
    linarith only [hHi, hma]
  let w := weightedAmp y (fun k => ‖k‖ ^ 2)
  have hw : Amplitude w ∧ normAmp w ≤ xNorm 2 y := by
    have h := weighted_amplitude_of_X hy (w := fun k => ‖k‖ ^ 2) (B := 1) (by fun_prop)
      (fun k => by
        rw [abs_of_nonneg (sq_nonneg _), one_mul, bracket, Real.sq_sqrt (by positivity)]
        linarith)
    simpa only [one_mul] using h
  let A := Real.sqrt q * q⁻¹ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₁ : A ≤ 1 := calc
    _ ≤ q * q⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hq₁)) (sq_nonneg _)
    _ = q⁻¹ := by rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    _ ≤ 1 := inv_le_one_of_one_le₀ hq₁
  let u := A • dilate q w
  have hu := line_valid (dilate_valid hq hw.1) A
  have huNorm : normAmp u ≤ xNorm 2 y := by
    change normAmp (A • dilate q w) ≤ xNorm 2 y
    rw [pathExport_norm_scaled hw.1 hq hA]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hA₁).trans hw.2
  have hz : z = Real.sqrt q • dilate q y := by
    simpa only [newtonShellLabel, one_mul, q, y, z] using pathExport_label_energy c f hq 1
  have hWeight (k : Space3) : bracket k ^ 2 = 1 + q⁻¹ ^ 2 * ‖q • k‖ ^ 2 := by
    rw [bracket, Real.sq_sqrt (by positivity), norm_smul, Real.norm_of_nonneg hq.le,
      mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]
  have hSplit : xWeight 2 z = z + u := by
    rw [hz]
    funext k i
    simp only [xWeight, weightedAmp, hWeight, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
      dilate, u, w, A, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
    ring
  have hAdd : normAmp (z + u) ≤ normAmp z + normAmp u := by
    rw [← ampLp_norm (amplitude_add hzA hu), ampLp_add hzA hu, ← ampLp_norm hzA, ← ampLp_norm hu]
    exact norm_add_le _ _
  refine ⟨hShell, ?_⟩
  change Amplitude (xWeight 2 z) ∧ normAmp (xWeight 2 z) ≤ 3 * Real.sqrt (c.mass*a)
  rw [hSplit]
  refine ⟨amplitude_add hzA hu, ?_⟩
  have hBudget := hAdd.trans (add_le_add hzNorm (huNorm.trans hY))
  linarith [Real.sqrt_nonneg (c.mass*a)]

/-- The lower-edge scalar has the same Taylor margin throughout the near
energy range, including all centres admitted by the hard upper cut. -/
theorem newton_wick_margin_near {c : Constants} {a b₀ L r : ℝ} (ha : 0 < a)
    (hSmall : newtonTaylorBudget c * Real.sqrt a ≤ min 1 b₀)
    (b ℓ : ℕ → ℝ) (j : ℕ) (hℓ : 1 ≤ ℓ j) (hL : 0 < L) (hr : 0 < r)
    {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a) / 4)
    (hNear : c.mass*a*r / 4 ≤ L * normAmp (toEnergy c f)^2)
    (hUpper : L * normAmp (toEnergy c f)^2 ≤ 2 * (c.mass*a) * r)
    (q : ℝ) :
    |(newtonWickValues c a b ℓ j (newtonShellLabel f L r) q).1| ≤ (b₀*a^3)/2 := by
  obtain ⟨hShell, hz, hZ⟩ := near_shell_strong ha hL hr hf hy hY hNear hUpper
  exact (edge_budget c).choose_spec.2 ha hSmall b ℓ j hℓ hShell hz hZ

end QG.Scalar.Fields
