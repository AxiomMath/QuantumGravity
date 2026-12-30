import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionJetPrices

/-! Order-two prices with the translation derivative's dilation factors. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private strongNorm strongNorm_to_chart chart_to_strongNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback
open private evaluation_profile eval_norm strongPoint_congr
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionJetPrices

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace
private abbrev First := Space3 →L[ℝ] ℝ
private abbrev Second := Space3 →L[ℝ] First
private local instance : NormedAddCommGroup First := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ First := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup Second := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Second := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Space3 →L[ℝ] Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

/-- Translation derivatives of the installed window carry the first
and second inverse powers of its dilation parameter. -/
theorem newton_scaled_window {η : Space3 → ℝ} (hη : ContDiff ℝ 4 η) (hηc : HasCompactSupport η) :
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ {θ θ' : Space3 → ℝ} {A R : ℝ}
      (L : TrialEinsteinCenterOperators η θ θ' A R),
      1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {y : Amp} (hy : X 2 y) (J : TrialEinsteinWindowPositionJets L hy) (b : Space3),
        ‖J.first b‖ ≤ J₀ * ‖trialStrongPoint hy‖ * A⁻¹ ∧
          ‖J.second b‖ ≤ J₀ * ‖trialStrongPoint hy‖ * (A⁻¹)^2 := by
  have hη₁ : ContDiff ℝ 3 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  have hη₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ η)) := hη₁.fderiv_right (by norm_num)
  obtain ⟨M₁, hM₁, hProfile₁⟩ := evaluation_profile (hη₁.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
    (hηc.fderiv (𝕜 := ℝ))
  obtain ⟨M₂, _, hProfile₂⟩ := evaluation_profile hη₂ ((hηc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  let M := max M₁ M₂
  let P₀ := ‖phaseEquiv.toContinuousLinearMap‖
  let P₁ := ‖phaseEquiv.symm.toContinuousLinearMap‖
  let J₀ := P₀ * (13 * M) * P₁
  have hM : 0 < M := zero_lt_one.trans_le (hM₁.trans (le_max_left _ _))
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀, P₀, P₁]; positivity
  refine ⟨J₀, hJ₀, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ y hy J b
  let x := trialStrongPoint hy
  have hAi : 0 < A⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hA)
  have hPrice {g : Space3 → ℝ} {m W : ℝ} (hm : m ≤ M) (hW : 0 < W)
      (hg : Measurable g) (hgi : Integrable g)
      (hf : trialEinsteinMultiplierBound (fun z => g (z-b)) (m * W))
      (hz : X 2 (trialLocalizedWave g θ θ' b y)) :
      ‖trialStrongPoint hz‖ ≤ J₀ * ‖x‖ * W := by
    have hBW := mul_le_mul_of_nonneg_right hm hW.le
    have hf' : trialEinsteinMultiplierBound (fun z => g (z-b)) (M * W) :=
      ⟨hf.1, hf.2.1, fun z => ⟨(hf.2.2 z).1.trans hBW, (hf.2.2 z).2.1.trans hBW,
        (hf.2.2 z).2.2.trans hBW⟩⟩
    have hNorm := trialEinsteinDifferentiatedWindow_strongBound hg hgi hθ hθ₁ hθR hθ' hθ'₁ b
      (mul_pos hM hW) hf' hy hz
    calc
      _ ≤ P₀ * strongNorm (trialStrongPoint hz) := strongNorm_to_chart _
      _ ≤ P₀ * (13 * (M * W) * strongNorm x) := mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
      _ ≤ P₀ * (13 * (M * W) * (P₁ * ‖x‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (chart_to_strongNorm x) (by positivity)) (norm_nonneg _)
      _ = _ := by dsimp [J₀]; ring
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hJ₀ (norm_nonneg _)) hAi.le)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    let T : First →L[ℝ] ℝ := (-A⁻¹) • ContinuousLinearMap.apply ℝ ℝ v
    have hT : ‖T‖ ≤ A⁻¹ * ‖v‖ := by
      dsimp only [T]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hAi.le]
      exact mul_le_mul_of_nonneg_left (eval_norm v) hAi.le
    let g (s : Space3) := 1 * T (fderiv ℝ η (A⁻¹ • s))
    have he (s : Space3) : -fderiv ℝ (fun z : Space3 => η (A⁻¹ • z)) s v = g s := by
      rw [fderiv_comp_smul]
      simp [g, T]
    obtain ⟨hg, hgi, hgb⟩ := hProfile₁ T hT hA (show |(1 : ℝ)| ≤ 1 by norm_num)
    obtain ⟨hy', hp⟩ := J.first_window b v
    have e := congrArg (fun f => trialLocalizedWave f θ θ' b y) (funext he)
    have hg' : X 2 (trialLocalizedWave g θ θ' b y) := e ▸ hy'
    have hNorm := hPrice (le_max_left M₁ M₂) (mul_pos hAi (norm_pos_iff.mpr hv)) hg hgi (hgb b) hg'
    rw [← strongPoint_congr e hy' hg', hp] at hNorm
    exact hNorm.trans_eq (by ring)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    by_cases hv : v = 0
    · simp [hv]
    by_cases hw : w = 0
    · simp [hw]
    let Evals := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ First v)
    let T : Second →L[ℝ] ℝ := (A⁻¹)^2 • Evals
    have hT : ‖T‖ ≤ (A⁻¹)^2 * (‖v‖ * ‖w‖) := by
      dsimp only [T]
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (eval_norm w) (eval_norm v) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    let g (s : Space3) := 1 * T (fderiv ℝ (fderiv ℝ η) (A⁻¹ • s))
    have he (s : Space3) : fderiv ℝ (fderiv ℝ (fun z : Space3 => η (A⁻¹ • z))) s v w = g s := by
      have hBump : trialEinsteinPositionBump η A 0 = (fun z : Space3 => η (A⁻¹ • z)) := by
        funext z
        simp only [trialEinsteinPositionBump, sub_zero]
      have h := trialEinsteinPositionBump_fderiv₂ (hη.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)) A 0 s
      rw [hBump, sub_zero] at h
      simpa [g, T, Evals] using congrArg (fun (Q : Second) => Q v w) h
    obtain ⟨hg, hgi, hgb⟩ := hProfile₂ T hT hA (show |(1 : ℝ)| ≤ 1 by norm_num)
    obtain ⟨hy', hp⟩ := J.second_window b v w
    have e := congrArg (fun f => trialLocalizedWave f θ θ' b y) (funext he)
    have hg' : X 2 (trialLocalizedWave g θ θ' b y) := e ▸ hy'
    have hW := mul_pos (pow_pos hAi 2) (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw))
    have hNorm := hPrice (le_max_right M₁ M₂) hW hg hgi (hgb b) hg'
    rw [← strongPoint_congr e hy' hg', hp] at hNorm
    exact hNorm.trans_eq (by ring)

end QG.Scalar.Laboratory
