import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Center derivatives of the scalar multiplier in the pullback of the
original wave evaluation. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm weakPair_abs weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Pointwise representatives for the differentiated window on a fixed
input. The first window has the translation minus sign, and the two
translation derivatives have positive sign. Both use the original tapers. -/
structure TrialEinsteinWindowPositionJets {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R)
    {y : Amp} (hy : X 2 y) where
  first : Space3 → Space3 →L[ℝ] E
  second : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] E
  first_rule : ∀ b, HasFDerivAt (fun s => L.localize s (trialStrongPoint hy)) (first b) b
  second_rule : ∀ b, HasFDerivAt first (second b) b
  first_window : ∀ b v : Space3,
    ∃ h : X 2 (trialLocalizedWave
        (fun s => -fderiv ℝ (fun z : Space3 => η (A⁻¹ • z)) s v) θ θ' b y),
      trialStrongPoint h = first b v
  second_window : ∀ b v w : Space3,
    ∃ h : X 2 (trialLocalizedWave
        (fun s => fderiv ℝ (fderiv ℝ (fun z : Space3 => η (A⁻¹ • z))) s v w) θ θ' b y),
      trialStrongPoint h = second b v w

/-- A pointwise form of the uniform W²,∞ bounds for the smooth center
multiplier. Its derivative estimates use operator norms on Cartesian
space. -/
def trialEinsteinMultiplierBound (f : Space3 → ℝ) (B : ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧
    ∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B

theorem trialEinsteinDensity_positionBounds (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (N : ℕ) (t β : ℝ) (q : Space3 → E)
        (q₁ : Space3 → Space3 →L[ℝ] E) (q₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] E),
      0 ≤ β → β ≤ t → t ≤ r →
      (∀ b, HasFDerivAt q (q₁ b) b) → (∀ b, HasFDerivAt q₁ (q₂ b) b) →
      (∀ b, ‖q b‖ ≤ t ∧ ‖q₁ b‖ ≤ t ∧ ‖q₂ b‖ ≤ t) →
      trialEinsteinMultiplierBound (fun b => trialEinsteinDensity c N β (q b)) (C * t ^ 5) := by
  obtain ⟨r, B, hr, hB, hDensity⟩ := trialEinsteinDensity_bounds c
  let W := ‖weakHilbert‖ + 1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨r, B * (1 + W ^ 2 + 2 * W ^ 2), hr, by positivity, ?_⟩
  intro N t β q q₁ q₂ hβ hβt htr hq₁ hq₂ hQ
  have ht := hβ.trans hβt
  let f := trialEinsteinDensity c N β
  let F := fun b => f (q b)
  have hweak (u : E) : weakNorm u ≤ W * ‖u‖ :=
    (weakHilbert.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (norm_nonneg _))
  have hd (b : Space3) : fderiv ℝ F b = (fderiv ℝ f (q b)).comp (q₁ b) := by
    have hf := trialEinsteinDensity_hasFDerivAt c N β (q b)
    change fderiv ℝ F b = _
    rw [hf.fderiv]
    exact (hf.comp b (hq₁ b)).fderiv
  have hdd (b v w : Space3) : fderiv ℝ (fderiv ℝ F) b v w =
      fderiv ℝ (fderiv ℝ f) (q b) (q₁ b v) (q₁ b w) +
        fderiv ℝ f (q b) (q₂ b v w) := by
    have h := trialEinsteinDensity_fderiv_hasFDerivAt c N β (q b)
    have hA : HasFDerivAt (fun s => fderiv ℝ f (q s))
        ((fderiv ℝ (fderiv ℝ f) (q b)).comp (q₁ b)) b := by
      rw [h.fderiv]
      exact HasFDerivAt.comp (G := E →L[ℝ] ℝ) b h (hq₁ b)
    have hB := hA.clm_comp (hq₂ b)
    have he : fderiv ℝ F = fun s => (fderiv ℝ f (q s)).comp (q₁ s) := funext hd
    rw [he, hB.fderiv]
    change fderiv ℝ f (q b) (q₂ b v w) + fderiv ℝ (fderiv ℝ f) (q b) (q₁ b v) (q₁ b w) = _
    ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b
    exact ((trialEinsteinDensity_hasFDerivAt c N β (q b)).comp b (hq₁ b)).differentiableAt
  · intro b
    have he : fderiv ℝ F = fun s => (fderiv ℝ f (q s)).comp (q₁ s) := funext hd
    rw [he]
    have h := trialEinsteinDensity_fderiv_hasFDerivAt c N β (q b)
    have hA := HasFDerivAt.comp (G := E →L[ℝ] ℝ) b h (hq₁ b)
    exact (hA.clm_comp (hq₂ b)).differentiableAt
  intro b
  obtain ⟨hq, ht₁, ht₂⟩ := hQ b
  obtain ⟨hVal, hGrad, hHess⟩ := hDensity N t β (q b) hβ hβt hq htr
  have hg (v : E) : |fderiv ℝ f (q b) v| ≤ (2 * W ^ 2 * B * t ^ 4) * ‖v‖ := by
    rw [(trialEinsteinDensity_hasFDerivAt c N β (q b)).fderiv]
    calc
      _ ≤ 2 * (weakNorm (trialEinsteinDensityGradient c N β (q b)) * weakNorm v) := weakPair_abs _ _
      _ ≤ 2 * ((W * (B * t ^ 4)) * (W * ‖v‖)) := by
        have h := (hweak (trialEinsteinDensityGradient c N β (q b))).trans
          (mul_le_mul_of_nonneg_left hGrad hW)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h (hweak v) (weakNorm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
  have h₁ (v : Space3) : ‖q₁ b v‖ ≤ t * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ht₁ (norm_nonneg _))
  have h₂ (v w : Space3) : ‖q₂ b v w‖ ≤ t * ‖v‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _))) (norm_nonneg _))
  let M := B * (1 + W ^ 2 + 2 * W ^ 2)
  have hM : 0 ≤ M * t ^ 5 := by dsimp [M]; positivity
  have hlay : B ≤ M := by dsimp [M]; nlinarith [mul_nonneg hB.le (sq_nonneg W)]
  refine ⟨hVal.trans (mul_le_mul_of_nonneg_right hlay (by positivity)), ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro v
    rw [hd, ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    apply (hg _).trans
    calc
      _ ≤ (2 * W ^ 2 * B * t ^ 4) * (t * ‖v‖) :=
        mul_le_mul_of_nonneg_left (h₁ v) (by positivity)
      _ = (B * (2 * W ^ 2) * t ^ 5) * ‖v‖ := by ring
      _ ≤ _ := by
        have hh : B * (2 * W ^ 2) ≤ M := by
          dsimp [M]
          nlinarith [mul_nonneg hB.le (sq_nonneg W)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (norm_nonneg _)
  · apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [Real.norm_eq_abs, hdd]
    refine (abs_add_le _ _).trans (add_le_add (hHess _ _) (hg _) |>.trans ?_)
    have hslot (v : Space3) : weakNorm (q₁ b v) ≤ W * (t * ‖v‖) :=
      (hweak _).trans (mul_le_mul_of_nonneg_left (h₁ v) hW)
    calc
      _ ≤ B * t ^ 3 * (W * (t * ‖v‖)) * (W * (t * ‖w‖)) +
          (2 * W ^ 2 * B * t ^ 4) * (t * ‖v‖ * ‖w‖) := by
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left (hslot v) (by positivity))
            (hslot w) (weakNorm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (h₂ v w) (by positivity))
      _ = (B * (W ^ 2 + 2 * W ^ 2) * t ^ 5) * ‖v‖ * ‖w‖ := by ring
      _ ≤ _ := by
        have hh : B * (W ^ 2 + 2 * W ^ 2) ≤ M := by dsimp [M]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh (by positivity)) (norm_nonneg _)) (norm_nonneg _)

end QG.Scalar.Scattering
