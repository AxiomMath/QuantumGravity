import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterMultiplier

/-! Rescale the Cartesian center to use a common bound on both position jets. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

private abbrev First := Space3 →L[ℝ] ℝ
private abbrev Second := Space3 →L[ℝ] First
private local instance : NormedAddCommGroup First := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ First := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup Second := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Second := ContinuousLinearMap.toNormedSpace

/-- A common multiplier bound for profiles with unscaled jets gives one
inverse width per derivative when the profile carries that width. -/
theorem newton_position_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ t B : ℝ} (hℓ : 1 ≤ ℓ) (f : E → ℝ)
    (hUniform : ∀ (q : Space3 → E) (q₁ : Space3 → Space3 →L[ℝ] E)
      (q₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] E),
      (∀ b, HasFDerivAt q (q₁ b) b) → (∀ b, HasFDerivAt q₁ (q₂ b) b) →
      (∀ b, ‖q b‖ ≤ t ∧ ‖q₁ b‖ ≤ t ∧ ‖q₂ b‖ ≤ t) →
      trialEinsteinMultiplierBound (fun b => f (q b)) B)
    (q : Space3 → E) (q₁ : Space3 → Space3 →L[ℝ] E)
    (q₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] E)
    (hq₁ : ∀ b, HasFDerivAt q (q₁ b) b) (hq₂ : ∀ b, HasFDerivAt q₁ (q₂ b) b)
    (hQ : ∀ b, ‖q b‖ ≤ t ∧ ‖q₁ b‖ ≤ t * ℓ⁻¹ ∧ ‖q₂ b‖ ≤ t * (ℓ⁻¹)^2) :
    let F := fun b => f (q b)
    Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) ∧ ∀ b,
      |F b| ≤ B ∧ ‖fderiv ℝ F b‖ ≤ B * ℓ⁻¹ ∧
        ‖fderiv ℝ (fderiv ℝ F) b‖ ≤ B * (ℓ⁻¹)^2 := by
  have hPos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hInv : 0 ≤ ℓ⁻¹ := (inv_pos.mpr hPos).le
  let Q (b : Space3) := q (ℓ • b)
  let Q₁ (b : Space3) := ℓ • q₁ (ℓ • b)
  let Q₂ (b : Space3) := ℓ^2 • q₂ (ℓ • b)
  have hScale : Differentiable ℝ (fun b : Space3 => ℓ • b) := by fun_prop
  have hQ₁ (b : Space3) : HasFDerivAt Q (Q₁ b) b := by
    have h := ((hq₁ (ℓ • b)).differentiableAt.comp b (hScale b)).hasFDerivAt
    change HasFDerivAt Q (fderiv ℝ (fun a : Space3 => q (ℓ • a)) b) b at h
    rw [fderiv_comp_smul, (hq₁ (ℓ • b)).fderiv] at h
    exact h
  have hQ₂ (b : Space3) : HasFDerivAt Q₁ (Q₂ b) b := by
    have hd : DifferentiableAt ℝ (fun a : Space3 => q₁ (ℓ • a)) b :=
      (hq₂ (ℓ • b)).differentiableAt.comp b (hScale b)
    have h := (hd.const_smul ℓ).hasFDerivAt
    change HasFDerivAt Q₁ (fderiv ℝ (fun a : Space3 => ℓ • q₁ (ℓ • a)) b) b at h
    rw [fderiv_fun_const_smul hd, fderiv_comp_smul, (hq₂ (ℓ • b)).fderiv,
      smul_smul, ← pow_two] at h
    exact h
  have hUniformJets (b : Space3) : ‖Q b‖ ≤ t ∧ ‖Q₁ b‖ ≤ t ∧ ‖Q₂ b‖ ≤ t := by
    obtain ⟨h₀, h₁, h₂⟩ := hQ (ℓ • b)
    refine ⟨h₀, ?_, ?_⟩
    · dsimp only [Q₁]
      rw [norm_smul, Real.norm_of_nonneg hPos.le]
      refine (mul_le_mul_of_nonneg_left h₁ hPos.le).trans_eq ?_
      rw [mul_comm t ℓ⁻¹, ← mul_assoc, mul_inv_cancel₀ hPos.ne', one_mul]
    · dsimp only [Q₂]
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg ℓ)).trans_eq ?_
      rw [mul_comm t ((ℓ⁻¹)^2), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hPos.ne', one_pow, one_mul]
  let F (b : Space3) := f (q b)
  let G (b : Space3) := f (Q b)
  have hG : trialEinsteinMultiplierBound G B := hUniform Q Q₁ Q₂ hQ₁ hQ₂ hUniformJets
  have hF : F = fun b : Space3 => G (ℓ⁻¹ • b) := by
    funext b
    simp [F, G, Q, smul_smul, mul_inv_cancel₀ hPos.ne']
  have hUnscale : Differentiable ℝ (fun b : Space3 => ℓ⁻¹ • b) := by fun_prop
  have hd : fderiv ℝ F = fun b : Space3 => ℓ⁻¹ • fderiv ℝ G (ℓ⁻¹ • b) := by
    rw [hF]
    funext b
    rw [fderiv_comp_smul]
  change Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) ∧ ∀ b,
    |F b| ≤ B ∧ ‖fderiv ℝ F b‖ ≤ B * ℓ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ F) b‖ ≤ B * (ℓ⁻¹)^2
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]
    exact hG.1.comp hUnscale
  · rw [hd]
    exact (hG.2.1.comp hUnscale).const_smul (ℓ⁻¹ : ℝ)
  · intro b
    obtain ⟨hb, hb₁, hb₂⟩ := hG.2.2 (ℓ⁻¹ • b)
    refine ⟨?_, ?_, ?_⟩
    · rw [hF]
      exact hb
    · rw [hd, norm_smul, Real.norm_of_nonneg hInv]
      exact (mul_le_mul_of_nonneg_left hb₁ hInv).trans_eq (mul_comm _ _)
    · have hComp : DifferentiableAt ℝ (fun a : Space3 => fderiv ℝ G (ℓ⁻¹ • a)) b :=
        (hG.2.1 (ℓ⁻¹ • b)).comp b (hUnscale b)
      rw [hd, fderiv_fun_const_smul hComp (ℓ⁻¹ : ℝ),
        fderiv_comp_smul, smul_smul, ← pow_two, norm_smul,
        Real.norm_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hb₂ (sq_nonneg _)).trans_eq (mul_comm _ _)

end QG.Scalar.Laboratory
