import QG.Scalar.Fields.Newton.Cubic.NewtonCellEnergy

/-! The inverse energy weight before and after rounding to a cell. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical.RadialDelay

set_option autoImplicit false

/-- The inverse power of one plus the modulus of the complex symbol. -/
def newtonCellWeight (k : ℕ) (z : ℂ) : ℂ :=
  ((((1 + ‖z‖) ^ k)⁻¹ : ℝ) : ℂ)

private theorem newtonCellWeight_norm (k : ℕ) (z : ℂ) :
    ‖newtonCellWeight k z‖ = ((1 + ‖z‖) ^ k)⁻¹ := by
  rw [newtonCellWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem newtonCellWeight_norm_le (k : ℕ) (z : ℂ) : ‖newtonCellWeight k z‖ ≤ 1 := by
  rw [newtonCellWeight_norm]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

theorem newtonCellWeight_borel (k : ℕ) : IsBoundedBorel (newtonCellWeight k) :=
  ⟨by unfold newtonCellWeight; fun_prop, 1, newtonCellWeight_norm_le k⟩

/-- One constant pays for the rounding error at the cell weight and
compares that weight with the inverse weight at the physical energy. -/
theorem newtonCellEnergy_weight (c : Constants) (M : UpperMesh) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ e ≥ (0 : ℝ),
      ‖(e : ℂ) - newtonCellEnergy c M e‖ ≤ C * ‖newtonCellWeight k (newtonCellEnergy c M e)‖ ∧
      ‖newtonCellWeight k (newtonCellEnergy c M e)‖ ≤ C * ‖newtonCellWeight k (e : ℂ)‖ := by
  obtain ⟨D, hD, hWidth₀⟩ := newtonCellEnergy_width c M 0
  obtain ⟨B, _, hWidth⟩ := newtonCellEnergy_width c M k
  let K := (1 + D) ^ k
  have hK : 0 ≤ K := pow_nonneg (by positivity) _
  have hCompare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y + D) :
      (1 + x) ^ k ≤ K * (1 + y) ^ k := by
    dsimp only [K]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ _
    nlinarith only [mul_nonneg hD hy, hxy]
  refine ⟨max (K * B) K, hK.trans (le_max_right _ _), fun e he => ?_⟩
  let z := newtonCellEnergy c M e
  let p := (1 + e) ^ k
  let q := (1 + ‖z‖) ^ k
  have hp : 0 < p := pow_pos (by positivity) _
  have hq : 0 < q := pow_pos (by positivity) _
  have hReal : ‖(e : ℂ)‖ = e := by
    rw [Complex.norm_real, Real.norm_of_nonneg he]
  have hDiff : ‖(e : ℂ) - z‖ ≤ D := by simpa using hWidth₀ e he
  have hEC : e ≤ ‖z‖ + D := by
    rw [← hReal]
    exact (norm_le_norm_add_norm_sub' (e : ℂ) z).trans (add_le_add le_rfl hDiff)
  have hCE : ‖z‖ ≤ e + D := by
    rw [← hReal]
    exact (norm_le_norm_add_norm_sub (e : ℂ) z).trans (add_le_add le_rfl hDiff)
  have hPQ : p ≤ K * q := hCompare he (norm_nonneg _) hEC
  have hQP : q ≤ K * p := hCompare (norm_nonneg _) he hCE
  have hQWidth : q * ‖(e : ℂ) - z‖ ≤ K * B := by
    calc
      _ ≤ (K * p) * ‖(e : ℂ) - z‖ := mul_le_mul_of_nonneg_right hQP (norm_nonneg _)
      _ ≤ K * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hWidth e he) hK
  rw [newtonCellWeight_norm, newtonCellWeight_norm, hReal]
  change ‖(e : ℂ) - z‖ ≤ max (K * B) K * q⁻¹ ∧ q⁻¹ ≤ max (K * B) K * p⁻¹
  constructor
  · have h := mul_le_mul_of_nonneg_right (le_max_left (K * B) K) (inv_nonneg.mpr hq.le)
    refine le_trans ?_ h
    rw [← div_eq_mul_inv, le_div_iff₀ hq, mul_comm _ q]
    exact hQWidth
  · have h := mul_le_mul_of_nonneg_right (le_max_right (K * B) K) (inv_nonneg.mpr hp.le)
    refine le_trans ?_ h
    rwa [← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_eq_div, div_le_iff₀ hq]

end QG.Scalar.Fields
