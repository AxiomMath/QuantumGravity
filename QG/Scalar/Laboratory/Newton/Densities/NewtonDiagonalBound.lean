import QG.Scalar.Laboratory.Newton.Densities.NewtonPolarization
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A uniform operator-norm bound from an algebraic diagonal bound. -/

noncomputable section

namespace QG.Scalar.Laboratory

open private selectorSign selectedSum from QG.Scalar.Laboratory.Newton.Densities.NewtonPolarization

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

private theorem factorial_balance (n : ℕ) : (n : ℝ) ^ n / n.factorial ≤ 3 ^ n := by
  calc
    _ ≤ Real.exp (n : ℝ) := by
      apply Real.pow_div_factorial_le_exp
      positivity
    _ = Real.exp 1 ^ n := by simpa only [mul_one] using Real.exp_nat_mul 1 n
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le n

private theorem selectorSign_norm (b : Fin n → Bool) : ‖selectorSign b‖ = 1 := by
  rw [selectorSign, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  cases b i <;> simp

omit [NormedSpace ℝ E] in
private theorem selectedSum_norm_le {a : ℝ} (ha : 0 ≤ a) (u : Fin n → E)
    (hu : ∀ i, ‖u i‖ ≤ a) (b : Fin n → Bool) : ‖selectedSum u b‖ ≤ (n : ℝ) * a := by
  calc
    _ ≤ ∑ i, ‖if b i then u i else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, a := by
      apply Finset.sum_le_sum
      intro i _
      cases b i <;> simp [ha, hu i]
    _ = _ := by simp [nsmul_eq_mul]

private theorem newtonPolarize_norm_le_on_unit (p : MultilinearMap ℝ (fun _ : Fin n => E) F)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (h : ∀ x : E, ‖x‖ ≤ r → ‖p (fun _ => x)‖ ≤ C)
    (u : Fin n → E) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖newtonPolarize p u‖ ≤ C * (6 / r) ^ n := by
  by_cases hn : n = 0
  · subst n
    have he : u = fun _ => (0 : E) := funext fun i => i.elim0
    rw [he, newtonPolarize_diagonal, pow_zero, mul_one]
    exact h 0 (by simpa only [norm_zero] using hr.le)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let a := r / (n : ℝ)
  have ha : 0 < a := div_pos hr hn₀
  let v : Fin n → E := fun i => a • u i
  have hv (i : Fin n) : ‖v i‖ ≤ a := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le (hu i)
  have hb (b : Fin n → Bool) : ‖p (fun _ => selectedSum v b)‖ ≤ C := by
    apply h
    exact (selectedSum_norm_le ha.le v hv b).trans_eq (mul_div_cancel₀ _ hn₀.ne')
  have hSum :
      ‖∑ b : Fin n → Bool, selectorSign b • p (fun _ => selectedSum v b)‖ ≤ (2 : ℝ) ^ n * C := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, selectorSign_norm, one_mul]
    calc
      _ ≤ ∑ _ : Fin n → Bool, C := Finset.sum_le_sum fun b _ => hb b
      _ = _ := by simp [nsmul_eq_mul]
  have hScaled :
      ‖newtonPolarize p v‖ ≤ (n.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ n * C) := by
    rw [newtonPolarize_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left hSum (by positivity)
  have hScaleEq : ‖newtonPolarize p v‖ = a ^ n * ‖newtonPolarize p u‖ := by
    dsimp only [v]
    rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      norm_smul, Real.norm_of_nonneg (pow_nonneg ha.le n)]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ n * C) / a ^ n := by
      apply (le_div_iff₀ (pow_pos ha n)).2
      rwa [mul_comm, ← hScaleEq]
    _ = C * ((n : ℝ) ^ n / n.factorial) * (2 / r) ^ n := by
      dsimp only [a]
      simp only [div_pow]
      field_simp
    _ ≤ C * 3 ^ n * (2 / r) ^ n := by gcongr; exact factorial_balance n
    _ = _ := by rw [mul_assoc, ← mul_pow, show 3 * (2 / r) = 6 / r by ring]

private theorem newtonPolarize_norm_le (p : MultilinearMap ℝ (fun _ : Fin n => E) F)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (h : ∀ x : E, ‖x‖ ≤ r → ‖p (fun _ => x)‖ ≤ C)
    (u : Fin n → E) : ‖newtonPolarize p u‖ ≤ (C * (6 / r) ^ n) * ∏ i, ‖u i‖ := by
  classical
  by_cases hZero : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hZero
    rw [(newtonPolarize p).map_coord_zero i hi, norm_zero,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, norm_zero]), mul_zero]
  push Not at hZero
  let v : Fin n → E := fun i => ‖u i‖⁻¹ • u i
  have hv (i : Fin n) : ‖v i‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (u i))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hZero i))]
  have he : (fun i => ‖u i‖ • v i) = u := by
    funext i
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hZero i)), one_smul]
  calc
    _ = (∏ i, ‖u i‖) * ‖newtonPolarize p v‖ := by
      conv_lhs => rw [← he]
      rw [MultilinearMap.map_smul_univ, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (∏ i, ‖u i‖) * (C * (6 / r) ^ n) :=
      mul_le_mul_of_nonneg_left (newtonPolarize_norm_le_on_unit p hr hC h v hv) (by positivity)
    _ = _ := mul_comm _ _

/-- A bounded algebraic diagonal admits a continuous multilinear representative
with degree-uniform geometric norm control on any real normed spaces. -/
theorem newton_diagonal_bound (p : MultilinearMap ℝ (fun _ : Fin n => E) F)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (h : ∀ x : E, ‖x‖ ≤ r → ‖p (fun _ => x)‖ ≤ C) :
    ∃ q : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F,
      (∀ x : E, q (fun _ => x) = p (fun _ => x)) ∧ ‖q‖ ≤ C * (6 / r) ^ n :=
  ⟨(newtonPolarize p).mkContinuous (C * (6 / r) ^ n) (newtonPolarize_norm_le p hr hC h),
    newtonPolarize_diagonal p, (newtonPolarize p).mkContinuous_norm_le (by positivity) _⟩

end QG.Scalar.Laboratory
