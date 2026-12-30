import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The geometric iteration of the local annular estimate. -/

open Filter
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A bounded sequence of norms on successively enlarged sets absorbs
its next term when the absorption factor beats the cutoff loss. -/
theorem annular_absorption {X : ℕ → ℝ} {δ σ A M : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hσ : 0 ≤ σ) (hδσ : δ * σ < 1) (hA : 0 ≤ A) (hBdd : ∀ n, X n ≤ M)
    (hStep : ∀ n, X n ≤ δ * X (n + 1) + A * σ ^ n) :
    X 0 ≤ A / (1 - δ * σ) := by
  let B := A / (1 - δ * σ)
  have hB : 0 ≤ B := div_nonneg hA (sub_nonneg.mpr hδσ.le)
  have hB_eq : B * (1 - δ * σ) = A := div_mul_cancel₀ _ (sub_pos.mpr hδσ).ne'
  let Y (n : ℕ) := X n - B * σ ^ n
  have hY (n : ℕ) : Y n ≤ δ * Y (n + 1) := by
    have he : B * σ ^ n - δ * (B * σ ^ (n + 1)) = A * σ ^ n := by
      rw [← hB_eq, pow_succ]
      ring
    dsimp only [Y]
    linarith only [hStep n, he]
  have hY₀ (n : ℕ) : Y 0 ≤ δ ^ n * Y n := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact ih.trans ((mul_le_mul_of_nonneg_left (hY n) (pow_nonneg hδ _)).trans_eq (by
        rw [pow_succ, mul_assoc]))
  have hBound (n : ℕ) : Y 0 ≤ δ ^ n * M :=
    (hY₀ n).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg hB (pow_nonneg hσ _))).trans (hBdd n)) (pow_nonneg hδ _))
  have hLim : Tendsto (fun n : ℕ => δ ^ n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ₁).mul_const M
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds hLim hBound
  change X 0 - B * σ ^ 0 ≤ 0 at hz
  rwa [pow_zero, mul_one, sub_nonpos] at hz

/-- The same iteration permits geometric growth of the cutoff Hessian,
provided that the absorption factor beats its growth rate. -/
theorem annular_absorption_of_geometric_growth {X : ℕ → ℝ} {δ σ A M : ℝ}
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (hδσ : δ * σ < 1) (hA : 0 ≤ A)
    (hBdd : ∀ n, X n ≤ M * σ ^ n)
    (hStep : ∀ n, X n ≤ δ * X (n + 1) + A * σ ^ n) :
    X 0 ≤ A / (1 - δ * σ) := by
  let Y (n : ℕ) := X n / σ ^ n
  have hY (n : ℕ) : Y n ≤ M := (div_le_iff₀ (pow_pos hσ n)).mpr (hBdd n)
  have hYStep (n : ℕ) : Y n ≤ (δ * σ) * Y (n + 1) + A * (1 : ℝ) ^ n := by
    unfold Y
    rw [one_pow, mul_one]
    apply (div_le_iff₀ (pow_pos hσ n)).mpr
    convert hStep n using 1
    rw [pow_succ, add_mul]
    field_simp
  have h := annular_absorption (X := Y) (δ := δ * σ) (σ := 1) (A := A) (M := M)
    (mul_nonneg hδ hσ.le) hδσ zero_le_one (by rwa [mul_one]) hA hY hYStep
  simpa only [Y, pow_zero, div_one, mul_one] using h

end QG.Scalar.Geometry.AuxiliaryPrice
