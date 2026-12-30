import QG.Scalar.Measurements.Stations.Readout.StationRowMean

/-! Rank and covariance trace bounds for scaled pulse factors. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open private stationHilbertSchmidt_nonneg from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal

set_option autoImplicit false

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

def stationMomentCost {ι : Type} [Fintype ι] (W M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
    (μ : ℝ) : ℝ := stationHilbertSchmidt M + |(M*W).trace-μ|

theorem stationPulseScale {B : ℝ} (hB : 1 ≤ B) :
    ∃ K ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] (W M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
      {d σ ω ε : ℝ}, 1 ≤ d → 0 ≤ σ → 0 ≤ ω → 0 ≤ ε → 1 ≤ d*ε^2 →
      σ*ω*d ≤ B → ‖W‖ ≤ B → (M.rank:ℝ) ≤ B*d →
      (∀ μ : ℝ, ‖M‖ ≤ B*ω → |(M*W).trace-μ| ≤ B*d*ω*ε →
        σ * stationMomentCost W M μ ≤ K*ε) ∧
      (‖M‖ ≤ B*ω^2 → σ^2 * stationMomentCost W M 0 ≤ K*ε^2 ∧
        σ^2 * |(M*W).trace| ≤ K*ε^2 ∧
        σ^2 * stationMomentCost W M (M*W).trace ≤ K*ε^3) ∧
      (‖M‖ ≤ B*ω^3 → σ^3 * stationMomentCost W M 0 ≤ K*ε^4) ∧
      (‖M‖ ≤ B → |(M*W).trace| ≤ K*d ∧ stationMomentCost W M (M*W).trace ≤ K*d*ε) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hPower (p q : ℕ) (hpq : p ≤ q) : B^p ≤ B^q := pow_le_pow_right₀ hB hpq
  have hB₂ : B ≤ B^2 := by simpa only [pow_one] using hPower 1 2 (by decide)
  have hK (n : ℕ) (hn : n ≤ 6) : B^n ≤ 2 * B^6 :=
    (hPower n 6 hn).trans (by linarith [pow_nonneg hB₀ 6])
  refine ⟨2 * B^6, (by simpa only [pow_zero] using hK 0 (by decide)), ?_⟩
  intro ι inst W M d σ ω ε hd hσ hω hε hDimension hScale hW hRank
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hσw : 0 ≤ σ * ω := mul_nonneg hσ hω
  have hBd : 1 ≤ B * d := one_le_mul_of_one_le_of_one_le hB hd
  have hRoot : Real.sqrt (M.rank : ℝ) ≤ B * d :=
    (Real.sqrt_le_sqrt hRank).trans (Real.sqrt_le_self_iff.mpr (Or.inr hBd))
  have hRootε : Real.sqrt (M.rank : ℝ) ≤ B * d * ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hRank.trans ?_⟩
    calc
      B*d ≤ (B*d) * (B * (d*ε^2)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hB hDimension)
      _ = (B*d*ε)^2 := by ring
  have hTraceRank : |(M*W).trace| ≤ (M.rank:ℝ) * ‖M‖ * B := by
    let I : Matrix (AxisIndex ι) (AxisIndex ι) ℝ := 1
    have hI : ‖I‖ ≤ 1 := by
      dsimp only [I]
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.norm_id_le
    have hRow := stationRowMean W I I M M hW hI hI (le_refl ‖M‖) (le_refl ‖M‖)
      (le_refl ‖I - I‖) (le_refl ‖M - M‖) (le_refl M.rank) (le_refl M.rank)
    simpa only [I, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, one_pow, one_mul]
      using hRow.2.2.2.2.1
  have hHS {a : ℝ} (ha : ‖M‖ ≤ B * a) : stationHilbertSchmidt M ≤ B^2*d*a := calc
    _ ≤ Real.sqrt (M.rank:ℝ) * ‖M‖ := stationMomentRankCost M
    _ ≤ (B*d) * (B*a) := mul_le_mul hRoot ha (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hHSε {a : ℝ} (ha : ‖M‖ ≤ B * a) : stationHilbertSchmidt M ≤ B^2*d*a*ε := calc
    _ ≤ Real.sqrt (M.rank:ℝ) * ‖M‖ := stationMomentRankCost M
    _ ≤ (B*d*ε) * (B*a) := mul_le_mul hRootε ha (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hTrace {a : ℝ} (ha : ‖M‖ ≤ B * a) : |(M*W).trace| ≤ B^3*d*a := calc
    _ ≤ (M.rank:ℝ) * ‖M‖ * B := hTraceRank
    _ ≤ (B*d) * (B*a) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul hRank ha (norm_nonneg _) (by positivity)) hB₀
    _ = _ := by ring
  have hRaw {a : ℝ} (ha : ‖M‖ ≤ B * a) : stationMomentCost W M 0 ≤ 2*B^3*d*a := by
    have ha₀ : 0 ≤ a := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans ha) (by linarith)
    rw [stationMomentCost, sub_zero]
    calc
      _ ≤ B^2*d*a + B^3*d*a := add_le_add (hHS ha) (hTrace ha)
      _ ≤ B^3*d*a + B^3*d*a := by
        gcongr
        decide
      _ = _ := by ring
  have hScaled {t a η : ℝ} {n : ℕ} (ht : 0 ≤ t) (hη : 0 ≤ η) (hn : n ≤ 3)
      (ha : ‖M‖ ≤ B * a) (h : t*d*a ≤ B^n*η) : t * stationMomentCost W M 0 ≤ 2*B^6*η := calc
    _ ≤ t * (2*B^3*d*a) := mul_le_mul_of_nonneg_left (hRaw ha) ht
    _ = 2*B^3*(t*d*a) := by ring
    _ ≤ 2*B^3*(B^n*η) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2*B^(3+n)*η := by rw [pow_add]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hPower (3+n) 6 (by omega)) (by norm_num)) hη
  have hStep : σ*ω ≤ B*ε^2 := calc
    _ ≤ (σ*ω)*(d*ε^2) := le_mul_of_one_le_right hσw hDimension
    _ = (σ*ω*d)*ε^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (sq_nonneg ε)
  have hSecond : σ^2*d*ω^2 ≤ B^2*ε^2 := calc
    _ = (σ*ω*d)*(σ*ω) := by ring
    _ ≤ B*(B*ε^2) := mul_le_mul hScale hStep hσw hB₀
    _ = _ := by ring
  have hThird : σ^3*d*ω^3 ≤ B^3*ε^4 := calc
    _ = (σ*ω*d)*(σ*ω)^2 := by ring
    _ ≤ B*(B*ε^2)^2 := mul_le_mul hScale (pow_le_pow_left₀ hσw hStep 2) (sq_nonneg _) hB₀
    _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ hM hμ
    rw [stationMomentCost]
    calc
      _ ≤ σ * (B^2*d*ω*ε + B*d*ω*ε) :=
        mul_le_mul_of_nonneg_left (add_le_add (hHSε hM) hμ) hσ
      _ ≤ σ * (B^2*d*ω*ε + B^2*d*ω*ε) := by gcongr
      _ = 2*B^2*(σ*ω*d)*ε := by ring
      _ ≤ 2*B^2*B*ε := by gcongr
      _ = 2*B^3*ε := by ring
      _ ≤ _ := by
        gcongr
        decide
  · intro hM
    have hCost := hScaled (n := 2) (sq_nonneg σ) (sq_nonneg ε) (by decide) hM hSecond
    refine ⟨hCost, ?_, ?_⟩
    · apply le_trans _ hCost
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
      rw [stationMomentCost, sub_zero]
      exact le_add_of_nonneg_left (stationHilbertSchmidt_nonneg M)
    · simp only [stationMomentCost, sub_self, abs_zero, add_zero]
      calc
        _ ≤ σ^2 * (B^2*d*ω^2*ε) := mul_le_mul_of_nonneg_left (hHSε hM) (sq_nonneg σ)
        _ = B^2 * (σ^2*d*ω^2) * ε := by ring
        _ ≤ B^2 * (B^2*ε^2) * ε := by gcongr
        _ = B^4*ε^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hK 4 (by decide)) (pow_nonneg hε _)
  · intro hM
    exact hScaled (n := 3) (pow_nonneg hσ _) (pow_nonneg hε _) (by decide) hM hThird
  · intro hM
    have hOne : ‖M‖ ≤ B * 1 := by rwa [mul_one]
    refine ⟨?_, ?_⟩
    · calc
        _ ≤ B^3*d := by simpa only [mul_one] using hTrace hOne
        _ ≤ _ := mul_le_mul_of_nonneg_right (hK 3 (by decide)) hd₀
    · simp only [stationMomentCost, sub_self, abs_zero, add_zero]
      calc
        _ ≤ B^2*d*ε := by simpa only [mul_one] using hHSε hOne
        _ ≤ _ := by
          gcongr
          exact hK 2 (by decide)

end QG.Scalar.Measurements.Stations
