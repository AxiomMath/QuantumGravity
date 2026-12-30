import QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensityBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterMultiplier

/-! The Cartesian position jets of the weighted removal density. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private weakHilbert weakNorm weakPair_abs weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev GramPhase := ↥freeSpace

private local instance : NormedAddCommGroup (Space3 →L[ℝ] GramPhase) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] GramPhase) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (GramPhase →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (GramPhase →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The scalar multiplier and both position derivatives are quartic in
the common strong bound on the profile and its two position jets. -/
theorem newtonGramDensity_positionBounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
      {t : ℝ} (q : Space3 → GramPhase) (q₁ : Space3 → Space3 →L[ℝ] GramPhase)
      (q₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] GramPhase),
      (∀ b, HasFDerivAt q (q₁ b) b) → (∀ b, HasFDerivAt q₁ (q₂ b) b) →
      (∀ b, ‖q b‖ ≤ t ∧ ‖q₁ b‖ ≤ t ∧ ‖q₂ b‖ ≤ t) →
      trialEinsteinMultiplierBound (fun b => newtonGramDensity hw hwC (q b)) (C * M * t ^ 4) := by
  obtain ⟨B, hB, hDensity⟩ := newtonGramDensity_bounds
  let W := ‖weakHilbert‖ + 1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let C := B * (1 + 3 * W ^ 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro w M hw hwC t q q₁ q₂ hq₁ hq₂ hQ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have ht : 0 ≤ t := (norm_nonneg _).trans (hQ 0).1
  let Q := B * M
  let K := Q * (1 + 3 * W ^ 2)
  have hQ₀ : 0 ≤ Q := mul_nonneg hB.le hM
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hBudget : C * M * t ^ 4 = K * t ^ 4 := by dsimp only [C, K, Q]; ring
  rw [hBudget]
  let f := newtonGramDensity hw hwC
  let F := fun b => f (q b)
  have hweak (u : GramPhase) : weakNorm u ≤ W * ‖u‖ :=
    (weakHilbert.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (norm_nonneg _))
  have hd (b : Space3) : fderiv ℝ F b = (fderiv ℝ f (q b)).comp (q₁ b) := by
    have hf := newtonGramDensity_hasFDerivAt hw hwC (q b)
    change fderiv ℝ F b = _
    rw [hf.fderiv]
    exact (hf.comp b (hq₁ b)).fderiv
  have hdd (b u v : Space3) : fderiv ℝ (fderiv ℝ F) b u v =
      fderiv ℝ (fderiv ℝ f) (q b) (q₁ b u) (q₁ b v) +
        fderiv ℝ f (q b) (q₂ b u v) := by
    have h := newtonGramDensity_fderiv_hasFDerivAt hw hwC (q b)
    have hA : HasFDerivAt (fun s => fderiv ℝ f (q s))
        ((fderiv ℝ (fderiv ℝ f) (q b)).comp (q₁ b)) b := by
      rw [h.fderiv]
      exact HasFDerivAt.comp (G := GramPhase →L[ℝ] ℝ) b h (hq₁ b)
    have hB := hA.clm_comp (hq₂ b)
    have he : fderiv ℝ F = fun s => (fderiv ℝ f (q s)).comp (q₁ s) := funext hd
    rw [he, hB.fderiv]
    change fderiv ℝ f (q b) (q₂ b u v) + fderiv ℝ (fderiv ℝ f) (q b) (q₁ b u) (q₁ b v) = _
    ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b
    exact ((newtonGramDensity_hasFDerivAt hw hwC (q b)).comp b (hq₁ b)).differentiableAt
  · intro b
    have he : fderiv ℝ F = fun s => (fderiv ℝ f (q s)).comp (q₁ s) := funext hd
    change DifferentiableAt ℝ (fderiv ℝ F) b
    rw [he]
    have h := newtonGramDensity_fderiv_hasFDerivAt hw hwC (q b)
    have hA := HasFDerivAt.comp (G := GramPhase →L[ℝ] ℝ) b h (hq₁ b)
    exact (hA.clm_comp (hq₂ b)).differentiableAt
  intro b
  obtain ⟨hq, ht₁, ht₂⟩ := hQ b
  obtain ⟨hVal, hGrad, hHess⟩ := hDensity hw hwC (q b) hq
  have hg (u : GramPhase) : |fderiv ℝ f (q b) u| ≤ (2 * W ^ 2 * Q * t ^ 3) * ‖u‖ := by
    rw [(newtonGramDensity_hasFDerivAt hw hwC (q b)).fderiv]
    have hGradWeak := (hweak (newtonGramDensityGradient hw hwC (q b))).trans
      (mul_le_mul_of_nonneg_left hGrad hW)
    calc
      _ ≤ 2 * (weakNorm (newtonGramDensityGradient hw hwC (q b)) * weakNorm u) := weakPair_abs _ _
      _ ≤ 2 * ((W * (Q * t ^ 3)) * (W * ‖u‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hGradWeak (hweak u) (weakNorm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
  have h₁ (u : Space3) : ‖q₁ b u‖ ≤ t * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ht₁ (norm_nonneg _))
  have h₂ (u v : Space3) : ‖q₂ b u v‖ ≤ t * ‖u‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _))) (norm_nonneg _))
  have hSlot (u : Space3) : weakNorm (q₁ b u) ≤ W * (t * ‖u‖) :=
    (hweak _).trans (mul_le_mul_of_nonneg_left (h₁ u) hW)
  have hValK : Q ≤ K := by dsimp only [K]; nlinarith [mul_nonneg hQ₀ (sq_nonneg W)]
  have hGradK : 2 * W ^ 2 * Q ≤ K := by dsimp only [K]; nlinarith [mul_nonneg hQ₀ (sq_nonneg W)]
  have hHessK : 3 * W ^ 2 * Q ≤ K := by dsimp only [K]; nlinarith
  refine ⟨hVal.trans (mul_le_mul_of_nonneg_right hValK (by positivity)), ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [hd, ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    apply (hg _).trans
    calc
      _ ≤ (2 * W ^ 2 * Q * t ^ 3) * (t * ‖u‖) :=
        mul_le_mul_of_nonneg_left (h₁ u) (by positivity)
      _ = (2 * W ^ 2 * Q) * t ^ 4 * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGradK (by positivity)) (norm_nonneg _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [Real.norm_eq_abs, hdd]
    refine (abs_add_le _ _).trans ((add_le_add (hHess _ _) (hg _)).trans ?_)
    calc
      _ ≤ Q * t ^ 2 * (W * (t * ‖u‖)) * (W * (t * ‖v‖)) +
        (2 * W ^ 2 * Q * t ^ 3) * (t * ‖u‖ * ‖v‖) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hSlot u) (by positivity))
          (hSlot v) (weakNorm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (h₂ u v) (by positivity))
      _ = (3 * W ^ 2 * Q) * t ^ 4 * ‖u‖ * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hHessK (by positivity)) (norm_nonneg _)) (norm_nonneg _)

end QG.Scalar.Laboratory
