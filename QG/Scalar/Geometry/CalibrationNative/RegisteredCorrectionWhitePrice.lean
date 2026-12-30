import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeCorrection
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceGrowth
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

/-! Uniform prices for the two white contributions on the correction ball. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson
open private affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
open private signedFreeLogPrice from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeNative
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

local instance whitePriceScreenMapAddGroup : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance whitePriceScreenMapNormedSpace : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance whitePriceEnergyDualAddGroup {b : ℝ} : NormedAddCommGroup (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance
local instance whitePriceEnergyDualNormedSpace {b : ℝ} : NormedSpace ℝ (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance

/-- The free white trace price is subpower in the original dyadic radius
for subpower shear strength per physical length and clock coefficient. -/
theorem signedFreeNativeTracePrice_registered_subpower (s : Schedule) {C ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (L strength t : ℕ → ℝ) (hL : ∀ j, 1 ≤ L j ∧ L j ≤ ℓ * r j)
    (hStrength : subpower atTop r (fun j => strength j / L j) 0)
    (ht : subpower atTop r t 0) :
    subpower atTop r (fun j => signedFreeNativeTracePrice C (s.band j) (L j) (strength j) (t j)) 0 := by
  have hBand := (s.slow s.band (by simp)).2.1
  have hRadius : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hLogSlow : subpower atTop r (fun j => Real.log (2 + 2 * ℓ) + Real.log (r j)) 0 := by
    intro ε hε
    exact hRadius.eventually (affineLog_subpower (Real.log_nonneg (by linarith : 1 ≤ 2 + 2 * ℓ))
      (by norm_num : 0 ≤ (1 : ℝ)) ε hε) |>.mono (fun _ h => by simpa only [one_mul, id_eq] using h)
  have hLog : subpower atTop r (fun j => Real.log (2 + 2 * L j)) 0 := by
    apply tubeRatio_subpower_of_paid_le hLogSlow
    refine .of_forall fun j => ⟨Real.log_nonneg (by linarith [(hL j).1]), ?_⟩
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hc : 0 < 2 + 2 * ℓ := by positivity
    rw [← Real.log_mul hc.ne' (zero_lt_one.trans_le hr).ne']
    apply Real.log_le_log (by linarith [(hL j).1])
    linarith [(hL j).2]
  have hScale := tubeRatio_subpower_add (tubeRatio_subpower_const 2)
    (tubeRatio_subpower_mul (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hBand) hLog)
  have hAbs : subpower atTop r (fun j => |strength j / L j|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hStrength ε hε
  have hAbsEq (j : ℕ) : |strength j| / L j = |strength j / L j| := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le (hL j).1)]
  simp only [signedFreeNativeTracePrice, signedFreeLogPrice, hAbsEq]
  exact tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_mul
    (tubeRatio_subpower_mul (tubeRatio_subpower_const C) (tubeRatio_subpower_pow ht 2))
    (tubeRatio_subpower_pow hBand 2)) (tubeRatio_subpower_pow hScale 2))
    (tubeRatio_subpower_pow hAbs 2)

/-- Bound one summand of the literal quartet expansion. The coefficient
price includes its first Fréchet derivative as an L∞-valued map. -/
theorem physicalTrace_summand_value_slope_paid {b : ℝ}
    (A : PhysicalTraceSummand (volume : Measure Space3) (SignedFreeNativeEnergy b) screenSpace)
    (U : SignedFreeNativeEnergy b →L[ℝ] screenSpace →L[ℝ] screenSpace)
    {z : SignedFreeNativeEnergy b} (hz : ‖z‖ ≤ 2) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hU : ‖U‖ ≤ S) (hLeft : ‖A.left‖ ≤ P) (hRight : ‖A.right‖ ≤ P)
    (hFirst : A.firstPrice ≤ P) (hSecond : A.secondPrice ≤ P)
    (hCoef : ‖A.coefficient z‖ ≤ P) (hSlope : ‖fderiv ℝ A.coefficient z‖ ≤ P) :
    let C₀ := (2 * (2 * S) + (2 * S) ^ 2) / 4
    let C₁ := (1 + 2 * S) * S / 2
    A.valuePrice U z ≤ P ^ 5 * (8 * C₀ + 4 * C₁) ∧
      A.slopePrice U z ≤ P ^ 5 * (8 * C₀ + 4 * C₁) := by
  intro C₀ C₁
  have hUz : ‖U z‖ ≤ 2 * S := (U.le_opNorm z).trans (by
    simpa only [mul_comm S 2] using mul_le_mul hU hz (norm_nonneg _) hS)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hCov : (2 * ‖U z‖ + ‖U z‖ ^ 2) / 4 ≤ C₀ := by dsimp only [C₀]; gcongr
  have hCov' : (1 + ‖U z‖) * ‖U‖ / 2 ≤ C₁ := by dsimp only [C₁]; gcongr
  have hCov₀ : 0 ≤ (2 * ‖U z‖ + ‖U z‖ ^ 2) / 4 := by positivity
  have hCov₁ : 0 ≤ (1 + ‖U z‖) * ‖U‖ / 2 := by positivity
  have hZ₂ : ‖z‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz _
  have hLR := mul_le_mul hLeft hRight (norm_nonneg _) hP
  have hWhite := mul_le_mul hFirst hSecond A.secondNonneg hP
  have hA₀C₀ := mul_le_mul hCoef hCov hCov₀ hP
  have hA₁C₀ := mul_le_mul hSlope hCov hCov₀ hP
  have hA₀C₁ := mul_le_mul hCoef hCov' hCov₁ hP
  constructor
  · unfold PhysicalTraceSummand.valuePrice
    calc
      _ ≤ P * P * 2 ^ 2 * (P * P) * P * C₀ := by
        exact mul_le_mul (mul_le_mul (mul_le_mul
          (mul_le_mul hLR hZ₂ (sq_nonneg _) (mul_nonneg hP hP))
          hWhite (mul_nonneg A.firstNonneg A.secondNonneg) (by positivity))
          hCoef (norm_nonneg _) (by positivity)) hCov hCov₀ (by positivity)
      _ = P ^ 5 * (4 * C₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hP _)
  · dsimp only [PhysicalTraceSummand.slopePrice]
    calc
      _ ≤ P * P * (P * P) * (2 * 2 * (P * C₀) + 2 ^ 2 * (P * C₀ + P * C₁)) := by
        rw [mul_assoc (2 * ‖z‖)]
        exact mul_le_mul
          (mul_le_mul hLR hWhite (mul_nonneg A.firstNonneg A.secondNonneg) (mul_nonneg hP hP))
          (add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) hA₀C₀
              (mul_nonneg (norm_nonneg _) hCov₀) (by norm_num))
            (mul_le_mul hZ₂ (add_le_add hA₁C₀ hA₀C₁) (by positivity) (by norm_num)))
          (by positivity) (by positivity)
      _ = _ := by ring

/-- Turn the finite white-term prices of the native Wick theorem into the
one paid ball estimate required by the registered correction symbol. -/
theorem physicalTrace_registered_white_ball_of_paid_summands (s : Schedule)
    (I : ℕ → Type) [∀ j, Fintype (I j)]
    (A : ∀ j, I j → PhysicalTraceSummand (volume : Measure Space3)
      (SignedFreeNativeEnergy (s.band j)) screenSpace)
    (U : ∀ j, SignedFreeNativeEnergy (s.band j) →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (T G : ∀ j, SignedFreeNativeEnergy (s.band j) → ℝ)
    (hT : ∀ j, ContDiff ℝ 2 (T j)) (hG : ∀ j, ContDiff ℝ 2 (G j))
    (P S Q : ℕ → ℝ) (hP₀ : ∀ j, 0 ≤ P j) (hS₀ : ∀ j, 0 ≤ S j) (hQ₀ : ∀ j, 0 ≤ Q j)
    (hP : subpower atTop r P 0) (hS : subpower atTop r S 0) (hQ : subpower atTop r Q 0)
    (hCount : subpower atTop r (fun j => (Fintype.card (I j) : ℝ)) 0)
    (hU : ∀ j, ‖U j‖ ≤ S j)
    (hPieces : ∀ j i (z : SignedFreeNativeEnergy (s.band j)), ‖z‖ ≤ 2 →
      ‖(A j i).left‖ ≤ P j ∧ ‖(A j i).right‖ ≤ P j ∧ (A j i).firstPrice ≤ P j ∧
        (A j i).secondPrice ≤ P j ∧ ‖(A j i).coefficient z‖ ≤ P j ∧
          ‖fderiv ℝ (A j i).coefficient z‖ ≤ P j)
    (hTrace : ∀ j z, ‖T j z‖ ≤ (1 / 2 : ℝ) * ∑ i, (A j i).valuePrice (U j) z ∧
      ‖fderiv ℝ (T j) z‖ ≤ (1 / 2 : ℝ) * ∑ i, (A j i).slopePrice (U j) z)
    (hFree : ∀ j z, ‖G j z‖ ≤ Q j * ‖z‖ ^ 2 ∧ ‖fderiv ℝ (G j) z‖ ≤ 2 * Q j * ‖z‖) :
    ∃ W : ℕ → ℝ, subpower atTop r W 0 ∧ ∀ j (z : SignedFreeNativeEnergy (s.band j)),
      ‖z‖ ≤ 2 → ‖(T j + G j) z‖ ≤ W j ∧ ‖fderiv ℝ (T j + G j) z‖ ≤ W j := by
  let M (_ : ℕ) := (2 : ℝ)
  let C₀ j := (2 * (S j * M j) + (S j * M j) ^ 2) / 4
  let C₁ j := (1 + S j * M j) * S j / 2
  let L j := P j ^ 5 * (8 * C₀ j + 4 * C₁ j)
  let W j := (1 / 2 : ℝ) * (Fintype.card (I j) : ℝ) * L j + 4 * Q j
  obtain ⟨hC₀, hC₁⟩ := registeredTrace_covariance_prices_subpower hS (tubeRatio_subpower_const 2)
  have hL : subpower atTop r L 0 := tubeRatio_subpower_mul (tubeRatio_subpower_pow hP 5)
    (tubeRatio_subpower_add (tubeRatio_subpower_mul (tubeRatio_subpower_const 8) hC₀)
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 4) hC₁))
  refine ⟨W, tubeRatio_subpower_add (tubeRatio_subpower_mul
    (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hCount) hL)
    (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hQ), ?_⟩
  intro j z hz
  have hCaps (i : I j) : (A j i).valuePrice (U j) z ≤ L j ∧ (A j i).slopePrice (U j) z ≤ L j := by
    obtain ⟨hl, hr, hp, hq, ha, hd⟩ := hPieces j i z hz
    have h := physicalTrace_summand_value_slope_paid (A j i) (U j) hz (hP₀ j) (hS₀ j)
      (hU j) hl hr hp hq ha hd
    simpa only [L, C₀, C₁, M, mul_comm (S j) 2] using h
  have hSum₀ := Finset.sum_le_sum fun (i : I j) (_ : i ∈ Finset.univ) => (hCaps i).1
  have hSum₁ := Finset.sum_le_sum fun (i : I j) (_ : i ∈ Finset.univ) => (hCaps i).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum₀ hSum₁
  obtain ⟨hT₀, hT₁⟩ := hTrace j z
  obtain ⟨hG₀, hG₁⟩ := hFree j z
  have hG₀' : ‖G j z‖ ≤ 4 * Q j := hG₀.trans (by
    have hZ₂ : ‖z‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz _
    calc
      _ ≤ Q j * 2 ^ 2 := mul_le_mul_of_nonneg_left hZ₂ (hQ₀ j)
      _ = _ := by ring)
  have hG₁' : ‖fderiv ℝ (G j) z‖ ≤ 4 * Q j := hG₁.trans (by
    calc
      _ ≤ 2 * Q j * 2 := mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num) (hQ₀ j))
      _ = _ := by ring)
  have hT₀' := hT₀.trans (mul_le_mul_of_nonneg_left hSum₀ (by norm_num))
  have hT₁' := hT₁.trans (mul_le_mul_of_nonneg_left hSum₁ (by norm_num))
  have hW (x : ℝ) : (1 / 2 : ℝ) * ((Fintype.card (I j) : ℝ) * L j) + x =
      (1 / 2 : ℝ) * (Fintype.card (I j) : ℝ) * L j + x := by ring
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add hT₀' hG₀').trans_eq (hW _))
  · rw [fderiv_add ((hT j).differentiable (by decide) z) ((hG j).differentiable (by decide) z)]
    exact (opNorm_add_le _ _).trans ((add_le_add hT₁' hG₁').trans_eq (hW _))

end QG.Scalar.Geometry
