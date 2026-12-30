import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledPositionWindow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

/-! Uniform strong prices of the literal first and second translated windows. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private strongNorm strongNorm_to_chart chart_to_strongNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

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

private theorem scale_multiplier {f : Space3 → ℝ} {M a : ℝ} (hf : trialEinsteinMultiplierBound f M)
    (ha : |a| ≤ 1) : trialEinsteinMultiplierBound (fun z => a * f z) M := by
  have h₁ (z : Space3) : fderiv ℝ (fun s => a * f s) z = a • fderiv ℝ f z :=
    fderiv_const_mul (hf.1 z) _
  have h₂ (z : Space3) : fderiv ℝ (fderiv ℝ (fun s => a * f s)) z = a • fderiv ℝ (fderiv ℝ f) z := by
    rw [funext h₁]
    exact fderiv_fun_const_smul (hf.2.1 z) a
  refine ⟨hf.1.const_mul a, by rw [funext h₁]; exact hf.2.1.const_smul a, ?_⟩
  intro z
  rw [abs_mul, h₁, h₂, norm_smul, norm_smul, Real.norm_eq_abs]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) ha).trans (hf.2.2 z).1,
    (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hf.2.2 z).2.1,
    (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hf.2.2 z).2.2⟩

private theorem dilate_scalar_profile {f : Space3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfi : Integrable f) {M A a : ℝ} (hM : 0 ≤ M) (hA : 1 ≤ A) (ha : |a| ≤ 1)
    (h₀ : ∀ z, |f z| ≤ M) (h₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ M)
    (h₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) :
    let g (z : Space3) := a * f (A⁻¹ • z)
    Measurable g ∧ Integrable g ∧ ∀ b, trialEinsteinMultiplierBound (fun z => g (z-b)) M := by
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hAi : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  refine ⟨?_, (hfi.comp_smul (inv_ne_zero hAp.ne')).const_mul a, ?_⟩
  · exact measurable_const.mul (hf.continuous.measurable.comp (by fun_prop))
  · intro b
    obtain ⟨hDiff, hDiff', hB⟩ := trialEinsteinPositionBump_multiplier hf hAp h₀ h₁ h₂ b
    have hLe : max M (max (A⁻¹*M) (A⁻¹^2*M)) ≤ M :=
      max_le le_rfl (max_le (mul_le_of_le_one_left hM hAi)
        (mul_le_of_le_one_left hM (pow_le_one₀ (inv_nonneg.mpr hAp.le) hAi)))
    exact scale_multiplier (f := trialEinsteinPositionBump f A b)
      ⟨hDiff, hDiff', fun z => ⟨(hB z).1.trans hLe,
        (hB z).2.1.trans hLe, (hB z).2.2.trans hLe⟩⟩ ha

/-- Apply a fixed scalar functional to a smooth compactly supported
vector profile. The dilation and an extra scalar of modulus at most one
preserve a common bound proportional to the functional's norm. -/
private theorem evaluation_profile {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Space3 → F} (hP : ContDiff ℝ 2 P) (hPc : HasCompactSupport P) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (L : F →L[ℝ] ℝ) {W A a : ℝ}, ‖L‖ ≤ W → 1 ≤ A → |a| ≤ 1 →
      let g (z : Space3) := a * L (P (A⁻¹ • z))
      Measurable g ∧ Integrable g ∧ ∀ b, trialEinsteinMultiplierBound (fun z => g (z-b)) (M*W) := by
  let _ : NormedAddCommGroup (Space3 →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (Space3 →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (Space3 →L[ℝ] Space3 →L[ℝ] F) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (Space3 →L[ℝ] Space3 →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let P₁ : Space3 → Space3 →L[ℝ] F := fderiv ℝ P
  let P₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] F := fderiv ℝ P₁
  have hP₁ : ContDiff ℝ 1 P₁ := hP.fderiv_right (by norm_num)
  have hP₂ : ContDiff ℝ 0 P₂ := hP₁.fderiv_right (by norm_num)
  have hP₁c : HasCompactSupport P₁ := HasCompactSupport.fderiv (𝕜 := ℝ) (f := P) hPc
  have hP₂c : HasCompactSupport P₂ := HasCompactSupport.fderiv (𝕜 := ℝ) (f := P₁) hP₁c
  have h₀' : ∃ U, ∀ z, ‖P z‖ ≤ U := hP.continuous.bounded_above_of_compact_support hPc
  have h₁' : ∃ U, ∀ z, ‖P₁ z‖ ≤ U := hP₁.continuous.bounded_above_of_compact_support hP₁c
  have h₂' : ∃ U, ∀ z, ‖P₂ z‖ ≤ U := hP₂.continuous.bounded_above_of_compact_support hP₂c
  rcases h₀' with ⟨U₀, hU₀⟩
  rcases h₁' with ⟨U₁, hU₁⟩
  rcases h₂' with ⟨U₂, hU₂⟩
  let M := max 1 (max U₀ (max U₁ U₂))
  refine ⟨M, le_max_left _ _, ?_⟩
  intro L W A a hL hA ha
  have hW := (norm_nonneg L).trans hL
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  let F₀ : Space3 → ℝ := L ∘ P
  let Q : (Space3 →L[ℝ] F) →L[ℝ] First := ContinuousLinearMap.compL ℝ Space3 F ℝ L
  have hQ : ‖Q‖ ≤ ‖L‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun T => ContinuousLinearMap.opNorm_comp_le L T)
  have hF : ContDiff ℝ 2 F₀ := L.contDiff.comp hP
  have hF₁ (z : Space3) : fderiv ℝ F₀ z = Q (P₁ z) :=
    (L.hasFDerivAt.comp z ((hP.differentiable (by norm_num)) z).hasFDerivAt).fderiv
  have hF₂ (z : Space3) : fderiv ℝ (fderiv ℝ F₀) z = Q.comp (P₂ z) := by
    rw [funext hF₁]
    exact (Q.hasFDerivAt.comp z ((hP₁.differentiable (by norm_num)) z).hasFDerivAt).fderiv
  have h₀ (z : Space3) : |F₀ z| ≤ M*W := by
    rw [← Real.norm_eq_abs]
    refine (L.le_opNorm (P z)).trans ?_
    exact (mul_le_mul hL ((hU₀ z).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _) hW).trans_eq (mul_comm _ _)
  have h₁ (z : Space3) : ‖fderiv ℝ F₀ z‖ ≤ M*W := by
    rw [hF₁]
    exact (Q.le_opNorm _).trans ((mul_le_mul (hQ.trans hL)
      ((hU₁ z).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      (norm_nonneg _) hW).trans_eq (mul_comm _ _))
  have h₂ (z : Space3) : ‖fderiv ℝ (fderiv ℝ F₀) z‖ ≤ M*W := by
    rw [hF₂]
    exact (ContinuousLinearMap.opNorm_comp_le Q _).trans ((mul_le_mul (hQ.trans hL)
      ((hU₂ z).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      (norm_nonneg _) hW).trans_eq (mul_comm _ _))
  exact dilate_scalar_profile hF (L.integrable_comp (hP.continuous.integrable_of_hasCompactSupport hPc))
    (mul_nonneg hM hW) hA ha h₀ h₁ h₂

private theorem eval_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Space3) :
    ‖ContinuousLinearMap.apply ℝ F v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T =>
    (T.le_opNorm v).trans_eq (mul_comm _ _)

private theorem strongPoint_congr {y z : Amp} (e : y = z) (hy : X 2 y) (hz : X 2 z) :
    trialStrongPoint hy = trialStrongPoint hz := by
  subst z
  rfl

/-- For the fixed smooth physical bump and both original tapers, the
literal first and second window derivatives have common order-two prices.
The prices precede the dilation, cutoff, center and input amplitude. -/
theorem trialEinsteinInstalledPositionJetPrices
    {η : Space3 → ℝ} (hη : ContDiff ℝ 4 η) (hηc : HasCompactSupport η) :
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ {θ θ' : Space3 → ℝ} {A R : ℝ}
      (L : TrialEinsteinCenterOperators η θ θ' A R),
      1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {y : Amp} (hy : X 2 y) (J : TrialEinsteinWindowPositionJets L hy) (b : Space3),
        ‖J.first b‖ ≤ J₀ * ‖trialStrongPoint hy‖ ∧ ‖J.second b‖ ≤ J₀ * ‖trialStrongPoint hy‖ := by
  have hη₁ : ContDiff ℝ 3 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  have hη₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ η)) := hη₁.fderiv_right (by norm_num)
  obtain ⟨M₁, hM₁, hProfile₁⟩ := evaluation_profile (hη₁.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
    (hηc.fderiv (𝕜 := ℝ))
  obtain ⟨M₂, hM₂, hProfile₂⟩ := evaluation_profile hη₂ ((hηc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  let M := max M₁ M₂
  let P₀ := ‖phaseEquiv.toContinuousLinearMap‖
  let P₁ := ‖phaseEquiv.symm.toContinuousLinearMap‖
  let J₀ := P₀ * (13*M) * P₁
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀, P₀, P₁]; positivity
  have hM₀ : 0 ≤ M := zero_le_one.trans (hM₁.trans (le_max_left _ _))
  refine ⟨J₀, hJ₀, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ y hy J b
  let x := trialStrongPoint hy
  have hAi₀ := inv_nonneg.mpr (zero_le_one.trans hA)
  have hAi := inv_le_one_of_one_le₀ hA
  have hAi₁ : |-A⁻¹| ≤ 1 := by rw [abs_neg, abs_of_nonneg hAi₀]; exact hAi
  have hAi₂ : |A⁻¹^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hAi₀ hAi
  have hChart (z : E) {W : ℝ} (hW : 0 ≤ W) (h : strongNorm z ≤ 13*(M*W)*strongNorm x) :
      ‖z‖ ≤ (J₀*‖x‖)*W := calc
    _ ≤ P₀ * strongNorm z := strongNorm_to_chart z
    _ ≤ P₀ * (13*(M*W)*strongNorm x) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ P₀ * (13*(M*W)*(P₁ * ‖x‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (chart_to_strongNorm x) (by positivity)) (norm_nonneg _)
    _ = _ := by dsimp [J₀]; ring
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hJ₀ (norm_nonneg _))
    intro v
    by_cases hv : v = 0
    · simp [hv]
    let T := ContinuousLinearMap.apply ℝ ℝ v
    let g (s : Space3) := -A⁻¹ * T (fderiv ℝ η (A⁻¹ • s))
    have he (s : Space3) : -fderiv ℝ (fun z : Space3 => η (A⁻¹ • z)) s v = g s := by
      rw [fderiv_comp_smul]
      simp [g, T]
    obtain ⟨hg, hgi, hgb⟩ := hProfile₁ T (eval_norm v) hA hAi₁
    obtain ⟨hy', hp⟩ := J.first_window b v
    have e := congrArg (fun f => trialLocalizedWave f θ θ' b y) (funext he)
    have hg' : X 2 (trialLocalizedWave g θ θ' b y) := e ▸ hy'
    have hB : 0 < M₁*‖v‖ := mul_pos (zero_lt_one.trans_le hM₁) (norm_pos_iff.mpr hv)
    have hNorm := trialEinsteinDifferentiatedWindow_strongBound hg hgi hθ hθ₁ hθR hθ' hθ'₁ b hB (hgb b) hy hg'
    rw [← strongPoint_congr e hy' hg', hp] at hNorm
    exact hChart _ (norm_nonneg _) (hNorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)) (by norm_num))
      (norm_nonneg _)))
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hJ₀ (norm_nonneg _))
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    by_cases hv : v = 0
    · simp [hv]
    by_cases hw : w = 0
    · simp [hw]
    let T := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ First v)
    let g (s : Space3) := A⁻¹^2 * T (fderiv ℝ (fderiv ℝ η) (A⁻¹ • s))
    have he (s : Space3) : fderiv ℝ (fderiv ℝ (fun z : Space3 => η (A⁻¹ • z))) s v w = g s := by
      have hBump : trialEinsteinPositionBump η A 0 = (fun z : Space3 => η (A⁻¹ • z)) := by
        funext z
        simp only [trialEinsteinPositionBump, sub_zero]
      have h := trialEinsteinPositionBump_fderiv₂ (hη.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)) A 0 s
      rw [hBump, sub_zero] at h
      simpa [g, T] using congrArg (fun (Q : Second) => Q v w) h
    have hT : ‖T‖ ≤ ‖v‖ * ‖w‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (eval_norm w) (eval_norm v) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    obtain ⟨hg, hgi, hgb⟩ := hProfile₂ T hT hA hAi₂
    obtain ⟨hy', hp⟩ := J.second_window b v w
    have e := congrArg (fun f => trialLocalizedWave f θ θ' b y) (funext he)
    have hg' : X 2 (trialLocalizedWave g θ θ' b y) := e ▸ hy'
    have hB : 0 < M₂*(‖v‖*‖w‖) := mul_pos (zero_lt_one.trans_le hM₂)
      (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw))
    have hNorm := trialEinsteinDifferentiatedWindow_strongBound hg hgi hθ hθ₁ hθR hθ' hθ'₁ b hB (hgb b) hy hg'
    rw [← strongPoint_congr e hy' hg', hp] at hNorm
    refine (hChart _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hNorm.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (mul_nonneg (norm_nonneg v) (norm_nonneg w))) (by norm_num)) (norm_nonneg _)))).trans_eq ?_
    ring

end QG.Scalar.Scattering
