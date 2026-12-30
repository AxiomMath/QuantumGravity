import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-! The common ordinary jet price is absorbable at the manuscript's
scale, for any fixed coefficient in the order-ten caps. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-- For order-ten cap coefficients bounded by `D * S ^ (1/100)`, the
coarse ordinary jet loss still satisfies `L² μ ≤ 1` eventually. -/
theorem eventually_carrierPhysicalMean_orderTen_scale {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop,
      let ε := S ^ (-1/2000 : ℝ)
      let μ := weakScale S
      let L := (1 + D) * S ^ (3/200 : ℝ)
      0 < ε ∧ ε ≤ 1 ∧ 0 ≤ μ ∧ 1 ≤ L ∧
        D * (ε ^ (10 : ℕ))⁻¹ * S ^ (1/100 : ℝ) ≤ L ∧
        L ^ 2 * μ ≤ 1 ∧ L * μ ^ 2 < δ := by
  have h₁ := (tendsto_weakScale_power (b := 3/100) (by norm_num)).const_mul ((1 + D) ^ 2)
  have hWeak : Tendsto weakScale atTop (𝓝 0) := by
    simpa using (tendsto_weakScale_power (b := 0) (by norm_num))
  have h₂ := (((tendsto_weakScale_power (b := 3/200) (by norm_num)).mul
    hWeak).const_mul (1 + D))
  simp only [mul_zero] at h₁ h₂
  filter_upwards [eventually_ge_atTop (1 : ℝ), h₁.eventually_lt_const zero_lt_one, h₂.eventually_lt_const hδ]
    with S hS hL₁ hL₂
  dsimp only
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hε : 0 < S ^ (-1/2000 : ℝ) := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : S ^ (-1/2000 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (by norm_num)
  have hμ : 0 ≤ weakScale S := by
    unfold weakScale
    exact mul_nonneg (Real.rpow_nonneg hS₀.le _) (Real.rpow_nonneg (Real.log_nonneg hS) _)
  have hJ : 1 ≤ S ^ (3/200 : ℝ) := Real.one_le_rpow hS (by norm_num)
  have hL : 1 ≤ (1 + D) * S ^ (3/200 : ℝ) :=
    hJ.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  refine ⟨hε,hε₁,hμ,hL,?_,?_,?_⟩
  · rw [mul_assoc, ← Real.rpow_mul_natCast hS₀.le, ← Real.rpow_neg hS₀.le, ← Real.rpow_add hS₀,
      show -((-1/2000 : ℝ) * ↑(10 : ℕ)) + 1/100 = 3/200 by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [mul_pow, ← Real.rpow_mul_natCast hS₀.le, show (3/200 : ℝ) * ↑(2 : ℕ) = 3/100 by norm_num,
      mul_assoc]
    exact hL₁.le
  · convert hL₂ using 1
    ring

end QG.Scalar.Geometry.AuxiliaryPrice
