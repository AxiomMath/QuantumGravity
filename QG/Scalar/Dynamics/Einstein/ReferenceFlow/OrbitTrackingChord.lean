import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Weak control of a tracking chord from two derivatives of the physical gradient. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

/-- Weak bounds on the linearized gradient and the gradient derivative
with one fixed velocity give the Hessian and variation bounds for tracking. -/
theorem orbit_tracking_chord {p q b : ↥freeSpace} {f : ↥freeSpace → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hp : NewtonKernelPair f) (hg : ContDiff ℝ ∞ (newtonGradient f))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, let x := q + s • (p-q)
      (∀ v, weakNorm (fderiv ℝ (newtonGradient f) x v) ≤ (1/2) * weakNorm v) ∧
        ∀ v, weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) x ![b,v]) ≤ K * weakNorm v) :
    NewtonEnergyChord (fun z => strongFree z + f z) p q b (2*K) := by
  let d := p-q
  let line (s : ℝ) := q + s • d
  let F (z : E) := strongFree z + f z
  let G := newtonGradient f
  let H (z v w : E) := fderiv ℝ (fderiv ℝ F) z v w
  have hFirst (z : E) :
      HasFDerivAt F (trialWeakPhasePair z + trialWeakPhasePair (G z)) z :=
    (strongFree_hasFDerivAt z).add (hp z)
  have hFirstEq : fderiv ℝ F = fun z => trialWeakPhasePair z + trialWeakPhasePair (G z) :=
    funext fun z => (hFirst z).fderiv
  have hSmoothF : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_fderiv.mpr ⟨fun z => (hFirst z).differentiableAt, ?_⟩
    rw [hFirstEq]
    exact trialWeakPhasePair.contDiff.add (trialWeakPhasePair.contDiff.comp hg)
  have hSecond (z : E) : HasFDerivAt (fderiv ℝ F)
      (trialWeakPhasePair + trialWeakPhasePair.comp (fderiv ℝ G z)) z := by
    rw [hFirstEq]
    exact trialWeakPhasePair.hasFDerivAt.add
      (trialWeakPhasePair.hasFDerivAt.comp z (hg.differentiable (by simp) z).hasFDerivAt)
  have hH (z v w : E) :
      H z v w = trialWeakPhasePair v w + trialWeakPhasePair (fderiv ℝ G z v) w := by
    unfold H
    rw [(hSecond z).fderiv]
    rfl
  have hSymm (z v w : E) : H z v w = H z w v :=
    (contDiff_infty.mp hSmoothF 2).contDiffAt.isSymmSndFDerivAt (by norm_num) v w
  have hLine (s : ℝ) : HasDerivAt line d s := by
    simpa only [line, one_smul] using ((hasDerivAt_id' s).smul_const d).const_add q
  have hDiff : Differentiable ℝ (fderiv ℝ G) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  let g (s : ℝ) := trialWeakPhasePair (fderiv ℝ G (line s) b) d
  let ev : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (trialWeakPhasePair.flip d).comp (ContinuousLinearMap.apply ℝ E b)
  let g' (s : ℝ) := trialWeakPhasePair (fderiv ℝ (fderiv ℝ G) (line s) d b) d
  have hDeriv (s : ℝ) : HasDerivWithinAt g (g' s) (Icc 0 1) s := by
    have hAt : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (line s)) (line s) :=
      (hDiff (line s)).hasFDerivAt
    have hBase : HasDerivAt (fderiv ℝ G ∘ line) (fderiv ℝ (fderiv ℝ G) (line s) d) s :=
      HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) s hAt (hLine s)
    have hTest : HasFDerivAt (⇑ev) ev (fderiv ℝ G (line s)) :=
      ContinuousLinearMap.hasFDerivAt (x := fderiv ℝ G (line s)) ev
    exact (hTest.comp_hasDerivAt s hBase).hasDerivWithinAt
  let price := (2*K) * weakNorm d ^ 2
  have hBound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖g' s‖ ≤ price := by
    have hSwap : fderiv ℝ (fderiv ℝ G) (line s) d b =
        iteratedFDeriv ℝ 2 G (line s) ![b,d] := by
      rw [iteratedFDeriv_two_apply]
      change fderiv ℝ (fderiv ℝ G) (line s) d b = fderiv ℝ (fderiv ℝ G) (line s) b d
      exact (contDiff_infty.mp hg 2).contDiffAt.isSymmSndFDerivAt (by norm_num) d b
    change ‖trialWeakPhasePair (fderiv ℝ (fderiv ℝ G) (line s) d b) d‖ ≤ price
    rw [Real.norm_eq_abs, hSwap]
    calc
      _ ≤ 2 * (weakNorm (iteratedFDeriv ℝ 2 G (line s) ![b,d]) * weakNorm d) := weakPair_abs _ _
      _ ≤ 2 * ((K * weakNorm d) * weakNorm d) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((h s hs).2 d) (weakNorm_nonneg d)) (by norm_num)
      _ = price := by dsimp only [price]; ring
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  change ∀ s ∈ Icc (0 : ℝ) 1,
    DifferentiableAt ℝ F (line s) ∧ DifferentiableAt ℝ (fderiv ℝ F) (line s) ∧
      (∀ v w, |H (line s) v w - trialWeakPhasePair v w| ≤ weakNorm v * weakNorm w) ∧
      |H (line s) d b - H q b d| ≤ price
  intro s hs
  refine ⟨(hFirst _).differentiableAt, (hSecond _).differentiableAt, ?_, ?_⟩
  · intro v w
    rw [hH, add_sub_cancel_left]
    calc
      _ ≤ 2 * (weakNorm (fderiv ℝ G (line s) v) * weakNorm w) := weakPair_abs _ _
      _ ≤ 2 * (((1/2) * weakNorm v) * weakNorm w) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((h s hs).1 v) (weakNorm_nonneg w)) (by norm_num)
      _ = _ := by ring
  · have hMean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => hDeriv t) hBound h₀ hs
    have hSmall : ‖s - 0‖ ≤ 1 := by
      simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
    have hPrice : 0 ≤ price := by dsimp only [price]; positivity
    have hLine₀ : line 0 = q := by simp [line]
    rw [hSymm (line s) d b, hH, hH, add_sub_add_left_eq_sub, ← hLine₀]
    change |g s - g 0| ≤ price
    rw [← Real.norm_eq_abs]
    exact hMean.trans (mul_le_of_le_one_right hPrice hSmall)

end QG.Scalar.Dynamics.Einstein
