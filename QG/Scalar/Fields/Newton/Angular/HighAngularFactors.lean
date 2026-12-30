import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Derivatives of the free-energy cutoff times the angular scalar. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private abbrev E := ↥freeSpace

set_option backward.isDefEq.respectTransparency false in
private theorem angular_profile_hasFDerivAt {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (s : ℝ) (x : E) :
    HasFDerivAt (fun y => p (s * strongFree y))
      ((deriv p (s * strongFree x) * s) • trialWeakPhasePair x) x := by
  simpa only [Function.comp_def, smul_smul] using
    (hp (s * strongFree x)).hasDerivAt.comp_hasFDerivAt x
      ((strongFree_hasFDerivAt x).const_mul s)

private theorem angular_factor_derivatives {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {g : E → ℝ} (hg : NewtonKernelPair g) (s K : ℝ) (x v : E) :
    let α (y : E) := s * K * deriv p (s * strongFree y) * g y
    let β (y : E) := K * p (s * strongFree y)
    DifferentiableAt ℝ α x ∧ DifferentiableAt ℝ β x ∧
      fderiv ℝ α x v = s * K *
        (s * deriv (deriv p) (s * strongFree x) * trialWeakPhasePair x v * g x +
          deriv p (s * strongFree x) * trialWeakPhasePair (newtonGradient g x) v) ∧
      fderiv ℝ β x v = s * K * deriv p (s * strongFree x) * trialWeakPhasePair x v := by
  intro α β
  have hp₁ := (contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)
  have ha := ((angular_profile_hasFDerivAt hp₁ s x).const_mul (s * K)).fun_mul (hg x)
  have hb := (angular_profile_hasFDerivAt (hp.differentiable (by simp)) s x).const_mul K
  refine ⟨ha.differentiableAt, hb.differentiableAt, ?_, ?_⟩
  · rw [show α = _ from rfl, ha.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · rw [show β = _ from rfl, hb.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring

/-- The cutoff derivative contributes a multiple of the base point to
the physical gradient. Its derivative retains both scalar product rules. -/
theorem high_angular_factors {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {g : E → ℝ} (hg : NewtonKernelPair g) (hSmooth : ContDiff ℝ ∞ (newtonGradient g))
    (s K : ℝ) :
    let f (y : E) := p (s * strongFree y) * (K * g y)
    let α (y : E) := s * K * deriv p (s * strongFree y) * g y
    let β (y : E) := K * p (s * strongFree y)
    (∀ x, newtonGradient f x = α x • x + β x • newtonGradient g x) ∧
      ∀ x v, fderiv ℝ (newtonGradient f) x v =
        (fderiv ℝ α x v • x + α x • v) +
          (fderiv ℝ β x v • newtonGradient g x + β x • fderiv ℝ (newtonGradient g) x v) := by
  intro f α β
  have hGradient : newtonGradient f = fun x => α x • x + β x • newtonGradient g x := by
    funext x
    apply newton_gradient_eq
    have hpF := (angular_profile_hasFDerivAt (hp.differentiable (by simp)) s x).fun_mul
      ((hg x).const_mul K)
    convert hpF using 1
    ext v
    simp only [α, β, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  refine ⟨congrFun hGradient, fun x v => ?_⟩
  have hFactors := angular_factor_derivatives hp hg s K x v
  have ha : DifferentiableAt ℝ α x := hFactors.1
  have hb : DifferentiableAt ℝ β x := hFactors.2.1
  have hG := (hSmooth.differentiable (by simp) x).hasFDerivAt
  have hDeriv : HasFDerivAt (fun y => α y • y + β y • newtonGradient g y)
      ((α x • ContinuousLinearMap.id ℝ E + (fderiv ℝ α x).smulRight x) +
        (β x • fderiv ℝ (newtonGradient g) x +
          (fderiv ℝ β x).smulRight (newtonGradient g x))) x :=
    (ha.hasFDerivAt.smul (hasFDerivAt_id x)).add (hb.hasFDerivAt.smul hG)
  rw [hGradient, hDeriv.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  exact congrArg₂ (· + ·) (add_comm _ _) (add_comm _ _)

/-- The cutoff factors retain a uniform weak price under the normalized
energy bound and fourth-order bounds on the angular scalar and its gradient. -/
theorem high_angular_factors_bound {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {g : E → ℝ}, NewtonKernelPair g →
      ∀ {s K : ℝ}, 1 ≤ s → |s * K| ≤ B →
      ∀ x : E, let d := weakNorm x
      d ≤ 1 → s * d ^ 2 ≤ B → |g x| ≤ d ^ 4 → weakNorm (newtonGradient g x) ≤ d ^ 4 →
      let α (y : E) := s * K * deriv p (s * strongFree y) * g y
      let β (y : E) := K * p (s * strongFree y)
      |α x| ≤ C * d ∧ |β x| ≤ C ∧
        ∀ v, |fderiv ℝ α x v| ≤ C * weakNorm v ∧ |fderiv ℝ β x v| ≤ C * weakNorm v := by
  have hp₁ := (contDiff_infty_iff_deriv.mp hp).2
  have hp₂ := (contDiff_infty_iff_deriv.mp hp₁).2
  obtain ⟨M₀, h₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain ⟨M₁, h₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    hp₁.continuous.continuousOn
  obtain ⟨M₂, h₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    hp₂.continuous.continuousOn
  let M := 1 + |M₀| + |M₁| + |M₂|
  have hM : 0 < M := by dsimp only [M]; positivity
  let C := 2 * B * M * (B + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₂ : 2 * B * M ≤ C :=
    le_mul_of_one_le_right (by positivity) (by linarith only [hB])
  have hC₁ : B * M ≤ C :=
    (le_mul_of_one_le_left (mul_nonneg hB.le hM.le) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (by simpa only [mul_assoc] using hC₂)
  refine ⟨C, hC, ?_⟩
  intro g hg s K hs hSK x d hd hdB hg₀ hg₁ α β
  have hd₀ : 0 ≤ d := weakNorm_nonneg x
  have hd₄ : d ^ 4 ≤ d := calc
    _ = d * d ^ 3 := by ring
    _ ≤ d := mul_le_of_le_one_right hd₀ (pow_le_one₀ hd₀ hd)
  have hK : |K| ≤ B := calc
    _ ≤ s * |K| := le_mul_of_one_le_left (abs_nonneg _) hs
    _ = |s * K| := by rw [abs_mul, abs_of_nonneg (zero_le_one.trans hs)]
    _ ≤ B := hSK
  have hInside : s * strongFree x ∈ Icc 0 B := by
    rw [strongFree_weakNorm]
    exact ⟨mul_nonneg (zero_le_one.trans hs) (sq_nonneg _), hdB⟩
  have hP₀ : |p (s * strongFree x)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (h₀ _ hInside).trans (by dsimp only [M]; linarith [le_abs_self M₀, abs_nonneg M₁, abs_nonneg M₂])
  have hP₁ : |deriv p (s * strongFree x)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (h₁ _ hInside).trans (by dsimp only [M]; linarith [abs_nonneg M₀, le_abs_self M₁, abs_nonneg M₂])
  have hP₂ : |deriv (deriv p) (s * strongFree x)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (h₂ _ hInside).trans (by dsimp only [M]; linarith [abs_nonneg M₀, abs_nonneg M₁, le_abs_self M₂])
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [show |α x| = |s * K * deriv p (s * strongFree x) * g x| from rfl, abs_mul, abs_mul]
    calc
      _ ≤ B * M * d := by gcongr; exact hg₀.trans hd₄
      _ ≤ C * d := mul_le_mul_of_nonneg_right hC₁ hd₀
  · rw [show |β x| = |K * p (s * strongFree x)| from rfl, abs_mul]
    exact (mul_le_mul hK hP₀ (abs_nonneg _) hB.le).trans hC₁
  · let w := weakNorm v
    have hw : 0 ≤ w := weakNorm_nonneg v
    have hPair : |trialWeakPhasePair x v| ≤ 2 * (d * w) := weakPair_abs x v
    have hGrad : |trialWeakPhasePair (newtonGradient g x) v| ≤ 2 * w :=
      (weakPair_abs _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hw (hg₁.trans (hd₄.trans hd))) (by norm_num))
    obtain ⟨_, _, hα, hβ⟩ := angular_factor_derivatives hp hg s K x v
    have hTerm₁ : |s * deriv (deriv p) (s * strongFree x) * trialWeakPhasePair x v * g x| ≤
        2 * M * B * w := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hs)]
      calc
        _ ≤ s * M * (2 * (d * w)) * d ^ 4 := by gcongr
        _ = 2 * M * (s * d ^ 2) * (d ^ 3 * w) := by ring
        _ ≤ 2 * M * B * w := by
          gcongr
          exact mul_le_of_le_one_left hw (pow_le_one₀ hd₀ hd)
    have hTerm₂ : |deriv p (s * strongFree x) * trialWeakPhasePair (newtonGradient g x) v| ≤
        2 * M * w := by
      rw [abs_mul]
      exact (mul_le_mul hP₁ hGrad (abs_nonneg _) hM.le).trans_eq (by ring)
    constructor
    · change |fderiv ℝ α x v| ≤ C * w
      rw [hα, abs_mul]
      calc
        _ ≤ B * (2 * M * B * w + 2 * M * w) :=
          mul_le_mul hSK ((abs_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)) (abs_nonneg _) hB.le
        _ = C * w := by dsimp only [C]; ring
    · change |fderiv ℝ β x v| ≤ C * w
      rw [hβ, abs_mul, abs_mul]
      calc
        _ ≤ B * M * (2 * (d * w)) := by gcongr
        _ ≤ B * M * (2 * w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw hd)
            (by norm_num)) (by positivity)
        _ = (2 * B * M) * w := by ring
        _ ≤ C * w := mul_le_mul_of_nonneg_right hC₂ hw

end QG.Scalar.Fields
