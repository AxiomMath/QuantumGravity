import QG.Scalar.Laboratory.Newton.Flow.NewtonWordDerivative
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyCoercive
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair

/-! Word energy estimates from pointwise weak bounds on the physical Hessian. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private zero_jets from QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

private theorem word_energy_fderiv {f : E → ℝ} (hp : NewtonKernelPair f) :
    fderiv ℝ f = trialWeakPhasePair ∘ newtonGradient f :=
  funext fun x => (hp x).fderiv

private theorem word_energy_smooth {f : E → ℝ} (hp : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) : ContDiff ℝ ∞ f := by
  apply contDiff_infty_iff_fderiv.mpr
  refine ⟨fun x => (hp x).differentiableAt, ?_⟩
  rw [word_energy_fderiv hp]
  exact trialWeakPhasePair.contDiff.comp hSmooth

private theorem word_energy_hessian_pair {f : E → ℝ} (hp : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (x v w : E) :
    trialWeakPhasePair (fderiv ℝ (newtonGradient f) x v) w =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := trialWeakPhasePair.hasFDerivAt.comp x
    ((hSmooth.differentiable (by simp) x).hasFDerivAt)
  rw [← word_energy_fderiv hp] at hD
  rw [hD.fderiv]
  rfl

private theorem word_energy_hessian_bound {f : E → ℝ} (hp : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) {x : E}
    (hNear : ∀ z, weakNorm (fderiv ℝ (newtonGradient f) x z) ≤ 1/2 * weakNorm z)
    (v w : E) :
    |fderiv ℝ (fderiv ℝ f) x v w| ≤ weakNorm v * weakNorm w := by
  rw [← word_energy_hessian_pair hp hSmooth]
  refine (weakPair_abs _ _).trans ?_
  calc
    _ ≤ 2 * ((1/2 * weakNorm v) * weakNorm w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hNear v) (weakNorm_nonneg w))
        (by norm_num)
    _ = _ := by ring

/-- After cancellation, the directional derivative of the weak Hessian
controls the base-point term and the remainder controls the moving slots. -/
theorem high_word_derivative {f : E → ℝ} {x w : ℝ → E} {t : ℝ} {v b r : E}
    {D : ℝ} (hx : HasDerivAt x v t) (hw : HasDerivAt w b t)
    (hp : NewtonKernelPair f) (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hNear : ∀ z, weakNorm (fderiv ℝ (newtonGradient f) (x t) z) ≤ 1/2 * weakNorm z)
    (hJet : ∀ z, weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) (x t) ![v, z]) ≤ D * weakNorm z)
    (hc : trialWeakPhasePair (w t + fderiv ℝ (newtonGradient f) (x t) (w t)) b =
      trialWeakPhasePair (w t + fderiv ℝ (newtonGradient f) (x t) (w t)) r) :
    ∃ d, HasDerivAt (fun s => trialWeakPhasePair (w s) (w s) +
        fderiv ℝ (fderiv ℝ f) (x s) (w s) (w s)) d t ∧
      |d| ≤ 2 * D * weakNorm (w t) ^ 2 + 6 * weakNorm (w t) * weakNorm r := by
  let H := fderiv ℝ (fderiv ℝ f)
  let q := fderiv ℝ (fun z => H z (w t) (w t)) (x t) v
  have hCancel : trialWeakPhasePair (w t) b + H (x t) (w t) b =
      trialWeakPhasePair (w t) r + H (x t) (w t) r := by
    simpa only [map_add, add_apply, word_energy_hessian_pair hp hSmooth] using hc
  have hDeriv := newton_word_energy_hasDerivAt (word_energy_smooth hp hSmooth) hx hw
  change HasDerivAt (fun s => trialWeakPhasePair (w s) (w s) + H (x s) (w s) (w s))
    (q + 2 * (trialWeakPhasePair (w t) b + H (x t) (w t) b)) t at hDeriv
  rw [hCancel] at hDeriv
  refine ⟨_, hDeriv, ?_⟩
  let test := (trialWeakPhasePair.flip (w t)).comp (ContinuousLinearMap.apply ℝ E (w t))
  have hTest :
      (fun z => H z (w t) (w t)) = test ∘ fderiv ℝ (newtonGradient f) :=
    funext fun z => (word_energy_hessian_pair hp hSmooth z (w t) (w t)).symm
  have hGrad' : ContDiff ℝ ∞ (fderiv ℝ (newtonGradient f)) :=
    hSmooth.fderiv_right (by simp)
  have hTest' := test.hasFDerivAt.comp (x t)
    ((hGrad'.differentiable (by simp) (x t)).hasFDerivAt)
  have hqPair : q =
      trialWeakPhasePair (iteratedFDeriv ℝ 2 (newtonGradient f) (x t) ![v, w t]) (w t) := by
    dsimp only [q]
    rw [hTest, hTest'.fderiv, iteratedFDeriv_two_apply]
    rfl
  have hq : |q| ≤ 2 * D * weakNorm (w t) ^ 2 := by
    rw [hqPair]
    refine (weakPair_abs _ _).trans ?_
    calc
      _ ≤ 2 * ((D * weakNorm (w t)) * weakNorm (w t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hJet (w t)) (weakNorm_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hHessian := word_energy_hessian_bound hp hSmooth hNear (w t) r
  refine (abs_add_le _ _).trans (add_le_add hq ?_)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (2 * (weakNorm (w t) * weakNorm r) + weakNorm (w t) * weakNorm r) :=
      mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (weakPair_abs (w t) r) hHessian)) (by norm_num)
    _ = _ := by ring

private theorem word_energy_kernel_zero {f : E → ℝ} (hp : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) {x : E}
    (hNear : ∀ z, weakNorm (fderiv ℝ (newtonGradient f) x z) ≤ 1/2 * weakNorm z) :
    ∃ B, NewtonKernelJets 0 x f ‖f x‖ B 1 := by
  let B := max ‖newtonGradient f x‖ (2 * weakNorm (newtonGradient f x))
  have hf := word_energy_smooth hp hSmooth
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hD.fderiv_right (by simp)
  refine ⟨B, hp x, zero_jets hf le_rfl, zero_jets hSmooth (le_max_left _ _), ?_, ?_, zero_le_one⟩
  · intro v
    apply zero_jets (hD.clm_apply contDiff_const)
    rw [Real.norm_eq_abs, word_energy_fderiv hp, Function.comp_apply]
    refine (weakPair_abs _ _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (weakNorm_nonneg v)
  · intro v w
    apply zero_jets ((hDD.clm_apply contDiff_const).clm_apply contDiff_const)
    simpa only [Real.norm_eq_abs, one_mul] using word_energy_hessian_bound hp hSmooth hNear v w

/-- A half-unit physical Hessian bound gives the same two-sided estimates
for the existing word energy. -/
theorem high_word_energy_bounds {f : E → ℝ} {y : Amp}
    (hy : SmoothEnergy y) (hp : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hNear : ∀ z, weakNorm (fderiv ℝ (newtonGradient f) (newtonPoint y) z) ≤ 1/2 * weakNorm z)
    {n : ℕ} (a : Fin n → Axis) :
    normAmp (spatialWord a y) ^ 2 ≤ newtonWordEnergy f a y ∧
      newtonWordEnergy f a y ≤ 3 * normAmp (spatialWord a y) ^ 2 := by
  obtain ⟨_, hKernel⟩ := word_energy_kernel_zero hp hSmooth hNear
  exact newton_word_energy_bounds hy hKernel a

/-- The same summed word energy is comparable to the squared Sobolev norm,
with the constant depending only on the order. -/
theorem high_sobolev_coercive (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {f : E → ℝ} {y : Amp},
      SmoothEnergy y → NewtonKernelPair f → ContDiff ℝ ∞ (newtonGradient f) →
      (∀ z, weakNorm (fderiv ℝ (newtonGradient f) (newtonPoint y) z) ≤ 1/2 * weakNorm z) →
      xNorm m y ^ 2 ≤ C * newtonSobolevEnergy f m y ∧
        newtonSobolevEnergy f m y ≤ C * xNorm m y ^ 2 := by
  obtain ⟨C, hC, hCompare⟩ := newton_sobolev_coercive m
  refine ⟨C, hC, fun hy hp hSmooth hNear => ?_⟩
  obtain ⟨_, hKernel⟩ := word_energy_kernel_zero hp hSmooth hNear
  exact hCompare hy hKernel

end QG.Scalar.Fields
