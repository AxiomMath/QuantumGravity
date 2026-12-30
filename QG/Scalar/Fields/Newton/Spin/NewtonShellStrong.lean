import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation
import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Strong energy control of the incident shell label on the mass support. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private pathExport_label_energy pathExport_norm_scaled from QG.Scalar.Laboratory.Paths.PathExportInverse

set_option autoImplicit false

/-- The mass support controls the unweighted shell energy, while the
quadratic Fourier weight decreases under the same dilation. -/
theorem newton_shell_strong {c : Constants} {a L r : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 < r)
    {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hsmall : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass * a) / 4)
    (hMass : movingOrderedWaitTaylorMassProfile c a (L/r * normAmp (toEnergy c f)^2) ≠ 0) :
    X 2 (toEnergy c (newtonShellLabel f L r)) ∧
      xNorm 2 (toEnergy c (newtonShellLabel f L r)) ≤ 3 * Real.sqrt (c.mass * a) := by
  let q := L/r
  let y := toEnergy c f
  let z := toEnergy c (newtonShellLabel f L r)
  have hq : 0 < q := div_pos hL hr
  have hma : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hyA := amplitude_norm_of_X hy
  have hNormSq : normAmp y ^ 2 ≤ (c.mass * a) / 16 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hyA.2.trans hsmall) 2
    rwa [div_pow, Real.sq_sqrt hma.le, show (4 : ℝ)^2 = 16 by norm_num] at h
  have hSupport := movingOrderedWaitTaylorMassProfile_support c ha hMass
  have hq₁ : 1 ≤ q := by
    by_contra! hq₁
    have hlow : (5/8 : ℝ) * (c.mass * a) < q * normAmp y ^ 2 := hSupport.1
    have hle := mul_le_of_le_one_left (sq_nonneg (normAmp y)) hq₁.le
    linarith
  obtain ⟨_, hzA, hzSq⟩ := newton_shell_label_spec hL hr hf hyA.1
  have hzNorm : normAmp z ≤ Real.sqrt ((7/4 : ℝ) * (c.mass * a)) := by
    apply (sq_le_sq₀ (show 0 ≤ normAmp z from Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
    change normAmp z ^ 2 = q * normAmp y ^ 2 at hzSq
    rw [hzSq, Real.sq_sqrt (by positivity)]
    exact hSupport.2.le
  let w := weightedAmp y (fun k => ‖k‖ ^ 2)
  have hw : Amplitude w ∧ normAmp w ≤ xNorm 2 y := by
    have h := weighted_amplitude_of_X hy (w := fun k => ‖k‖ ^ 2) (B := 1) (by fun_prop)
      (fun k => by
        rw [abs_of_nonneg (sq_nonneg _), one_mul, bracket, Real.sq_sqrt (by positivity)]
        linarith)
    simpa only [one_mul] using h
  let A := Real.sqrt q * q⁻¹ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₁ : A ≤ 1 := by
    have hScale : A = q⁻¹ ^ (3/2 : ℝ) := by
      dsimp only [A]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q⁻¹ 2, ← Real.rpow_neg_eq_inv_rpow,
        ← Real.rpow_add hq, ← Real.rpow_neg_eq_inv_rpow]
      norm_num
    rw [hScale]
    exact Real.rpow_le_one (inv_nonneg.mpr hq.le) (inv_le_one_of_one_le₀ hq₁) (by norm_num)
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
  have hUpper : Real.sqrt ((7/4 : ℝ) * (c.mass * a)) ≤ 2 * Real.sqrt (c.mass * a) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hma.le]
    linarith
  change Amplitude (xWeight 2 z) ∧ normAmp (xWeight 2 z) ≤ 3 * Real.sqrt (c.mass * a)
  rw [hSplit]
  refine ⟨amplitude_add hzA hu, ?_⟩
  have hBudget := hAdd.trans (add_le_add (hzNorm.trans hUpper) (huNorm.trans hsmall))
  linarith [Real.sqrt_nonneg (c.mass * a)]

end QG.Scalar.Fields
