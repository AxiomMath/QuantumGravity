import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureTravel
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative comparison of the aperture travel density with the cubic
mass law on the full physical time interval. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Barriers

/-- A discrepancy bound for the instantaneous rate gives a time-linear
error in the cubic mass law. -/
theorem apertureEvolution_cube_error {d : Taper} {f : ℝ → ℝ} {ε : ℝ}
    (ha : discrepancy d ε) (hf₀ : f 0 = 1)
    (hf : ∀ y ∈ Icc (0 : ℝ) 200, f y ∈ Ioo (0.97 : ℝ) 1.01 ∧
      HasDerivAt f (-accepted d (f y)) y)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 200) :
    |f y^3 - (1 - 3*statRate d*y)| ≤ 3*(1.01 : ℝ)^2*ε*y := by
  let E (s : ℝ) := f s^3 - (1 - 3*statRate d*s)
  let D (s : ℝ) := -3*(f s)^2*(accepted d (f s) - statRate d/(f s)^2)
  have hB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 200) : (0 : ℝ) < f s :=
    (by norm_num : (0 : ℝ) < 0.97).trans (hf s hs).1.1
  have hE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 200) : HasDerivAt E (D s) s := by
    have hd₁ := (hf s hs).2.pow 3
    have hd₂ := (hasDerivAt_const s (1 : ℝ)).fun_sub
      ((hasDerivAt_id' s).const_mul (3*statRate d))
    apply (hd₁.fun_sub hd₂).congr_deriv
    dsimp only [D, id_eq]
    norm_num
    field_simp [(hB s hs).ne']
    ring
  have hε : 0 ≤ ε := (abs_nonneg _).trans
    (ha (f y) (Ioo_subset_Icc_self (hf y hy).1))
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 200) : ‖D s‖ ≤ 3*(1.01 : ℝ)^2*ε := by
    simp only [D, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (sq_nonneg (f s))]
    have hRate := ha (f s) (Ioo_subset_Icc_self (hf s hs).1)
    have hSq : (f s)^2 ≤ (1.01 : ℝ)^2 := pow_le_pow_left₀ (hB s hs).le (hf s hs).1.2.le _
    calc
      _ ≤ 3*(f s)^2*ε := mul_le_mul_of_nonneg_left hRate (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num)) hε
  have hMean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hE s hs).hasDerivWithinAt) hD (convex_Icc (0 : ℝ) 200)
    (left_mem_Icc.2 (by norm_num)) hy
  have hE₀ : E 0 = 0 := by simp [E,hf₀]
  rw [hE₀, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy.1] at hMean
  exact hMean

/-- The cubic approximation error is bounded uniformly for times up to 200. -/
theorem apertureEvolution_cube_uniform {d : Taper} {f : ℝ → ℝ} {ε : ℝ}
    (ha : discrepancy d ε) (hf₀ : f 0 = 1)
    (hf : ∀ y ∈ Icc (0 : ℝ) 200, f y ∈ Ioo (0.97 : ℝ) 1.01 ∧
      HasDerivAt f (-accepted d (f y)) y)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 200) :
    |f y^3 - (1 - 3*statRate d*y)| ≤ 600*(1.01 : ℝ)^2*ε := by
  have hε := (abs_nonneg _).trans (ha (f y) (Ioo_subset_Icc_self (hf y hy).1))
  calc
    _ ≤ 3*(1.01 : ℝ)^2*ε*y := apertureEvolution_cube_error ha hf₀ hf hy
    _ ≤ 3*(1.01 : ℝ)^2*ε*200 := mul_le_mul_of_nonneg_left hy.2 (by positivity)
    _ = _ := by ring

/-- The corresponding positive cube-root mass law also has a uniform
error bound on the full time interval. -/
theorem apertureEvolution_mass_uniform {d : Taper} {f : ℝ → ℝ} {ε : ℝ}
    (hr : statRate d ∈ Ioo (0 : ℝ) 0.0001)
    (ha : discrepancy d ε) (hf₀ : f 0 = 1)
    (hf : ∀ y ∈ Icc (0 : ℝ) 200, f y ∈ Ioo (0.97 : ℝ) 1.01 ∧
      HasDerivAt f (-accepted d (f y)) y)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 200) :
    |f y - (1 - 3*statRate d*y)^((1 : ℝ)/3)| ≤ 600*(1.01 : ℝ)^2*ε/(0.97 : ℝ)^2 := by
  let z := 1 - 3*statRate d*y
  let m := z^((1 : ℝ)/3)
  have hRy : statRate d*y ≤ (0.0001 : ℝ)*200 :=
    mul_le_mul hr.2.le hy.2 hy.1 (by norm_num)
  have hz : 0 < z := by dsimp [z]; linarith only [hRy]
  have hm : 0 ≤ m := Real.rpow_nonneg hz.le _
  have hCube : m^3 = z := by
    change (z^((1 : ℝ)/3))^3 = z
    rw [← Real.rpow_mul_natCast hz.le]
    norm_num
  have hflo := (hf y hy).1.1
  have hfpos : 0 < f y := (by norm_num : (0 : ℝ) < 0.97).trans hflo
  have hSq : (0.97 : ℝ)^2 ≤ (f y)^2 := pow_le_pow_left₀ (by norm_num) hflo.le _
  have hSum : (0.97 : ℝ)^2 ≤ (f y)^2 + f y*m + m^2 := by
    linarith only [hSq, mul_nonneg hfpos.le hm, sq_nonneg m]
  have he : f y^3-z = (f y-m)*((f y)^2+f y*m+m^2) := by rw [← hCube]; ring
  change |f y-m| ≤ _
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < (0.97 : ℝ)^2)).mpr
  calc
    |f y-m| * (0.97 : ℝ)^2 ≤ |f y-m| * ((f y)^2+f y*m+m^2) :=
      mul_le_mul_of_nonneg_left hSum (abs_nonneg _)
    _ = |f y^3-z| := by
      rw [he, abs_mul, abs_of_nonneg ((sq_nonneg (0.97 : ℝ)).trans hSum)]
    _ ≤ _ := apertureEvolution_cube_uniform ha hf₀ hf hy

end QG.Scalar.Barriers
