import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! The exact screened pullbacks for the installed physical center gradient. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakPair_self from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_mem from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private centerMultiply_eq_vectorRealMul vectorRealMul_inner
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private local instance : NormedAddCommGroup (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private local instance : NormedAddCommGroup (Space3 →L[ℝ] Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private abbrev E := ↥freeSpace
private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Position := Lp V 2 (volume : Measure Space3)
private abbrev PhaseToPosition := HilbertPhase →L[ℝ] Position
private def strongNorm (z : E) := ‖phaseEquiv.symm z.val‖

private theorem strongNorm_to_chart (z : E) :
    ‖z‖ ≤ ‖phaseEquiv.toContinuousLinearMap‖ * strongNorm z := by
  change ‖z.val‖ ≤ _
  simpa only [strongNorm, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
    phaseEquiv.toContinuousLinearMap.le_opNorm (phaseEquiv.symm z.val)

private theorem chart_to_strongNorm (z : E) :
    strongNorm z ≤ ‖phaseEquiv.symm.toContinuousLinearMap‖ * ‖z‖ :=
  phaseEquiv.symm.toContinuousLinearMap.le_opNorm z.val

private theorem trialWeakPhasePair_left_injective {x y : E}
    (h : ∀ z : E, trialWeakPhasePair x z = trialWeakPhasePair y z) : x = y := by
  have hfun : trialWeakPhasePair x = trialWeakPhasePair y := by
    ext z
    exact h z
  have hz : trialWeakPhasePair (x-y) (x-y) = 0 := by
    simp only [map_sub, hfun, sub_self, zero_apply]
  rw [weakPair_self] at hz
  change 2 * ‖weakHilbert (x-y)‖ ^ 2 = 0 at hz
  have hw : ‖weakHilbert (x-y)‖ = 0 := by nlinarith [norm_nonneg (weakHilbert (x-y))]
  exact sub_eq_zero.mp (weakHilbert_injective ((norm_eq_zero.mp hw).trans (map_zero _).symm))

private def weakScreenedProduct (U V' : PhaseToPosition) (f : Space3 → ℝ) (x : E) : HilbertPhase :=
  hilbertFreeSpace.starProjection (V'.adjoint (trialEinsteinCenterMultiply f (U (weakHilbert x))))

private theorem centerMultiply_sub_window {f g : Space3 → ℝ} {Bf Bg Bd : ℝ}
    (hf : trialEinsteinMultiplierBound f Bf) (hg : trialEinsteinMultiplierBound g Bg)
    (hd : trialEinsteinMultiplierBound (fun z => f z - g z) Bd) (p : Position) :
    trialEinsteinCenterMultiply (fun z => f z - g z) p =
      trialEinsteinCenterMultiply f p - trialEinsteinCenterMultiply g p := by
  apply Lp.ext
  filter_upwards [trialEinsteinCenterMultiply_ae hd p, trialEinsteinCenterMultiply_ae hf p,
    trialEinsteinCenterMultiply_ae hg p, Lp.coeFn_sub (trialEinsteinCenterMultiply f p)
      (trialEinsteinCenterMultiply g p)] with z hd' hf' hg' hsub
  rw [hd', hsub, Pi.sub_apply, hf', hg', sub_smul]

private theorem positionBump_difference_bound {η : Space3 → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) {A : ℝ} (hA : 1 ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b b' : Space3, dist b b' < δ →
      trialEinsteinMultiplierBound
        (fun z => trialEinsteinPositionBump η A b z - trialEinsteinPositionBump η A b' z) ε := by
  have hη₁ : ContDiff ℝ 1 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  have hη₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ η)) := hη₁.fderiv_right (by norm_num)
  obtain ⟨d₀, hd₀, h₀⟩ := Metric.uniformContinuous_iff.mp
    (hηc.uniformContinuous_of_continuous hη.continuous) ε hε
  obtain ⟨d₁, hd₁, h₁⟩ := Metric.uniformContinuous_iff.mp
    ((hηc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hη₁.continuous) ε hε
  obtain ⟨d₂, hd₂, h₂⟩ := Metric.uniformContinuous_iff.mp
    (((hηc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hη₂.continuous) ε hε
  let δ := min d₀ (min d₁ d₂)
  refine ⟨δ, lt_min hd₀ (lt_min hd₁ hd₂), ?_⟩
  intro b b' hb
  let f := trialEinsteinPositionBump η A b
  let g := trialEinsteinPositionBump η A b'
  have hf : ContDiff ℝ 2 f := hη.comp (by fun_prop : ContDiff ℝ 2 (fun x : Space3 => A⁻¹ • (x-b)))
  have hg : ContDiff ℝ 2 g := hη.comp (by fun_prop : ContDiff ℝ 2 (fun x : Space3 => A⁻¹ • (x-b')))
  have hf₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hd₁ (z : Space3) : fderiv ℝ (fun s => f s - g s) z = fderiv ℝ f z - fderiv ℝ g z :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.sub
      (hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).fderiv
  have hd₂ (z : Space3) : fderiv ℝ (fderiv ℝ (fun s => f s - g s)) z =
      fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ g) z := by
    rw [funext hd₁]
    exact ((hf₁.differentiable (by norm_num)).differentiableAt.hasFDerivAt.sub
      (hg₁.differentiable (by norm_num)).differentiableAt.hasFDerivAt).fderiv
  refine ⟨(hf.sub hg).differentiable (by norm_num),
    ((hf.sub hg).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num), ?_⟩
  intro z
  have hAi₀ : 0 ≤ A⁻¹ := inv_nonneg.mpr (zero_le_one.trans hA)
  have hAi : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hDist : dist (A⁻¹ • (z - b)) (A⁻¹ • (z - b')) < δ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hAi₀]
    have he : z - b - (z - b') = b' - b := by abel
    rw [he, norm_sub_rev, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hAi).trans_lt hb
  have hc₀ := h₀ (hDist.trans_le (min_le_left _ _))
  have hc₁ := h₁ (hDist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hc₂ := h₂ (hDist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm] at hc₁ hc₂
  change |f z - g z| ≤ ε ∧ _
  refine ⟨hc₀.le, ?_, ?_⟩
  · rw [hd₁, trialEinsteinPositionBump_fderiv, trialEinsteinPositionBump_fderiv,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hAi₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hAi).trans hc₁.le
  · rw [hd₂, trialEinsteinPositionBump_fderiv₂ hη, trialEinsteinPositionBump_fderiv₂ hη,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hAi₀ hAi)).trans hc₂.le

/-- The installed pullback has the exact two-screen Fourier formulas,
weighted bounds for both legs, and strong continuity in the center.
The common operator budget is independent of the cutoffs and tapers. -/
theorem trialEinsteinInstalledGradientPullback
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {θ θ' : Space3 → ℝ} {A R : ℝ}
      (L : TrialEinsteinCenterOperators η θ θ' A R),
      1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∃ P : TrialEinsteinCenterPullback L,
        (∀ b, ‖L.localize b‖ ≤ K ∧ ‖P.localizeAdjoint b‖ ≤ K) ∧
        (∀ (f : Space3 → ℝ) (B : ℝ), trialEinsteinMultiplierBound f B → ∀ x : E,
          ‖P.wavePullback f x‖ ≤ K * B * ‖x‖ ∧ strongNorm (P.wavePullback f x) ≤ 13 * B * strongNorm x) ∧
        (∀ x, Continuous (fun b => P.localizeAdjoint b x)) := by
  obtain ⟨K₀, hK₀, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨B₀, _, hBump⟩ := trialEinsteinPositionBump_multiplier_uniform hη hηc hη₀
  let C₀ := ‖phaseEquiv.toContinuousLinearMap‖ * 13 * ‖phaseEquiv.symm.toContinuousLinearMap‖
  let K := max K₀ C₀
  refine ⟨K, hK₀.trans (le_max_left _ _), ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁
  obtain ⟨P, hP⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  let U := trialEinsteinTaperedPosition hθ (taper_abs hθ₁)
  let V' := trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)
  let f (b : Space3) := trialEinsteinPositionBump η A b
  have hfb (b : Space3) : trialEinsteinMultiplierBound (f b) B₀ := hBump A hA b
  have hg : Measurable (fun y : Space3 => η (A⁻¹ • y)) :=
    hη.continuous.measurable.comp (by fun_prop)
  have hgi : Integrable (fun y : Space3 => η (A⁻¹ • y)) :=
    (hη.continuous.integrable_of_hasCompactSupport hηc).comp_smul
      (inv_ne_zero (zero_lt_one.trans_le hA).ne')
  have hLoc (b : Space3) (x : E) : weakHilbert (L.localize b x) = weakScreenedProduct U V' (f b) x :=
    trialEinsteinInstalledLocalizer_eq L hg (fun _ => hη₀ _) hgi hθ hθ₁ hθR hθ' hθ'₁ b (hfb b) x
  have hAdj (b : Space3) (x : E) : weakHilbert (P.localizeAdjoint b x) = weakScreenedProduct V' U (f b) x := by
    obtain ⟨y, he, _⟩ := trialEinsteinScreenedPositionMultiply (hfb b) hθ' (taper_abs hθ'₁) hθ (taper_abs hθ₁) x
    have he' : weakHilbert y = weakScreenedProduct V' U (f b) x := he
    have hy : P.localizeAdjoint b x = y := by
      apply trialWeakPhasePair_left_injective
      intro v
      rw [P.localize_identity]
      change 2 * ⟪weakHilbert x, weakHilbert (L.localize b v)⟫_ℝ =
        2 * ⟪weakHilbert y, weakHilbert v⟫_ℝ
      rw [hLoc, he', weakScreenedProduct, weakScreenedProduct,
        hilbertFreeSpace.inner_starProjection_left_eq_right,
        hilbertFreeSpace.starProjection_eq_self_iff.mpr (weakHilbert_mem v),
        ← hilbertFreeSpace.inner_starProjection_left_eq_right,
        hilbertFreeSpace.starProjection_eq_self_iff.mpr (weakHilbert_mem x),
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      simp only [centerMultiply_eq_vectorRealMul (hfb b), vectorRealMul_inner]
    rw [hy, he']
  have hCompare (x y : E) {B : ℝ} (hB : 0 ≤ B) (h : strongNorm y ≤ 13 * B * strongNorm x) :
      ‖y‖ ≤ C₀ * B * ‖x‖ := calc
    _ ≤ _ := strongNorm_to_chart y
    _ ≤ ‖phaseEquiv.toContinuousLinearMap‖ * (13 * B * strongNorm x) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ ‖phaseEquiv.toContinuousLinearMap‖ * (13 * B * (‖phaseEquiv.symm.toContinuousLinearMap‖ * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (chart_to_strongNorm x) (by positivity)) (norm_nonneg _)
    _ = _ := by dsimp [C₀]; ring
  refine ⟨P, (fun b => ⟨(hP b).1.trans (le_max_left _ _), (hP b).2.1.trans (le_max_left _ _)⟩), ?_, ?_⟩
  · intro g B hB x
    obtain ⟨y, hy, hNorm⟩ := trialEinsteinTaperedPosition_strongPullback hB hθ (taper_abs hθ₁) x
    have hEq : P.wavePullback g x = y := by
      apply trialWeakPhasePair_left_injective
      intro v
      rw [P.wave_identity g x v ⟨B, hB⟩]
      symm
      exact trialEinsteinCenterWavePullback_pair_of_L2 L U
        (trialEinsteinTaperedPosition_ae L hθ (taper_abs hθ₁) hθR) g x y v _
        (by
          filter_upwards [trialEinsteinCenterMultiply_ae hB (U (weakHilbert x)),
            trialEinsteinTaperedPosition_ae L hθ (taper_abs hθ₁) hθR x] with b hb hWave
          rw [hb, hWave]) hy
    rw [hEq]
    have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB.2.2 0).1
    exact ⟨(hCompare x y hB₀ hNorm).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB₀) (norm_nonneg _)), hNorm⟩
  · intro x
    apply Metric.continuous_iff.mpr
    intro b ε hε
    let M := C₀ * ‖x‖ + 1
    have hM : 0 < M := by dsimp [M, C₀]; positivity
    let e := ε / M
    have he : 0 < e := div_pos hε hM
    obtain ⟨δ, hδ, hδ₁⟩ := positionBump_difference_bound hη hηc hA he
    refine ⟨δ, hδ, ?_⟩
    intro b' hb'
    have hd := hδ₁ b' b hb'
    obtain ⟨y, hy, hNorm⟩ := trialEinsteinScreenedPositionMultiply hd hθ' (taper_abs hθ'₁) hθ (taper_abs hθ₁) x
    have hy' : weakHilbert y = weakScreenedProduct V' U (fun z => f b' z - f b z) x := hy
    have hEq : P.localizeAdjoint b' x - P.localizeAdjoint b x = y := by
      apply weakHilbert_injective
      rw [map_sub, hAdj, hAdj, hy']
      simp only [weakScreenedProduct, centerMultiply_sub_window (hfb b') (hfb b) hd, map_sub]
    rw [dist_eq_norm, hEq]
    exact (hCompare x y he.le hNorm).trans_lt (calc
      _ = e * (C₀ * ‖x‖) := by ring
      _ < e * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) he
      _ = ε := div_mul_cancel₀ _ hM.ne')

end QG.Scalar.Scattering
