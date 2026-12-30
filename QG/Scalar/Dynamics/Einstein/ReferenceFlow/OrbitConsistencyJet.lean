import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniform control of first differences by the strong gradient jet. -/

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open Scattering Geometry.Dirichlet
open QG.Scalar.Laboratory (NewtonKernelJets newtonGradient)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- A uniform first gradient jet on the ball controls the first difference
quotient on the half ball in any bounded moving direction. -/
theorem orbit_consistency_jet {f : ℕ → E → ℝ} {r D : ℝ} (hr : 0 < r)
    (h : ∀ n z, ‖z‖ ≤ r → NewtonKernelJets 1 z (f n) D D D)
    {u v : ℕ → E} {t : ℕ → ℝ} {B : ℝ} (hu : ∀ n, ‖u n‖ ≤ r/2)
    (hv : ∀ n, ‖v n‖ ≤ B) (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => (f n (u n + t n • v n) - f n (u n)) / t n -
      trialWeakPhasePair (newtonGradient (f n) (u n)) (v n)) atTop (𝓝 0) := by
  let G (n : ℕ) := newtonGradient (f n)
  have hB : 0 ≤ B := (norm_nonneg (v 0)).trans (hv 0)
  have hD : 0 ≤ D := (h 0 0 (by simpa only [norm_zero] using hr.le)).nonneg
  have hLipschitz (n : ℕ) {z w : E} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
      ‖G n z - G n w‖ ≤ D * ‖z-w‖ := by
    apply (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G n)
    · intro p hp
      exact (h n p (mem_closedBall_zero_iff.mp hp)).gradient.smooth.differentiable (by simp) p
    · intro p hp
      simpa only [G, norm_iteratedFDeriv_one] using
        (h n p (mem_closedBall_zero_iff.mp hp)).gradient.bound 1 le_rfl
    · exact mem_closedBall_zero_iff.mpr hw
    · exact mem_closedBall_zero_iff.mpr hz
  have hPairNorm : 0 ≤ ‖trialWeakPhasePair‖ := ContinuousLinearMap.opNorm_nonneg _
  let K := ‖trialWeakPhasePair‖ * D * B^2
  have hRate : Tendsto (fun n => t n * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht₀.mul_const K
  have hSmall : ∀ᶠ n in atTop, t n * B ≤ r/2 :=
    (ht₀.mul_const B).eventually_le_const (by simpa only [zero_mul] using half_pos hr)
  refine squeeze_zero_norm' ?_ hRate
  filter_upwards [hSmall] with n hn
  let p (s : ℝ) := u n + s • v n
  have hStep (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t n)) : ‖s • v n‖ ≤ t n * B := by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left (hv n) hs.1).trans (mul_le_mul_of_nonneg_right hs.2 hB)
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t n)) : ‖p s‖ ≤ r :=
    (norm_add_le _ _).trans ((add_le_add (hu n) (hStep s hs)).trans (by linarith only [hn]))
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t n)) :
      HasDerivAt (fun q => f n (p q)) (trialWeakPhasePair (G n (p s)) (v n)) s := by
    have hPath : HasDerivAt p (v n) s := by
      simpa only [p, one_smul] using ((hasDerivAt_id' s).smul_const (v n)).const_add (u n)
    exact (h n (p s) (hp s hs)).derivative.comp_hasDerivAt s hPath
  obtain ⟨s, hs, hSlope⟩ := exists_hasDerivAt_eq_slope (fun q => f n (p q))
    (fun s => trialWeakPhasePair (G n (p s)) (v n)) (ht n)
    (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq => hd q ⟨hq.1.le, hq.2.le⟩)
  have hs' : s ∈ Icc (0 : ℝ) (t n) := ⟨hs.1.le, hs.2.le⟩
  have hGrad : ‖G n (p s) - G n (u n)‖ ≤ D * (t n * B) := by
    refine (hLipschitz n (hp s hs') ((hu n).trans (by linarith only [hr]))).trans ?_
    rw [show p s - u n = s • v n from add_sub_cancel_left _ _]
    exact mul_le_mul_of_nonneg_left (hStep s hs') hD
  have hPair := DFunLike.congr_fun (map_sub trialWeakPhasePair (G n (p s)) (G n (u n))) (v n)
  change trialWeakPhasePair (G n (p s) - G n (u n)) (v n) =
    trialWeakPhasePair (G n (p s)) (v n) - trialWeakPhasePair (G n (u n)) (v n) at hPair
  have hQuot :
      trialWeakPhasePair (G n (p s)) (v n) = (f n (u n + t n • v n) - f n (u n)) / t n := by
    simpa only [p, zero_smul, add_zero, sub_zero] using hSlope
  change ‖(f n (u n + t n • v n) - f n (u n)) / t n - trialWeakPhasePair (G n (u n)) (v n)‖ ≤ _
  rw [← hQuot, ← hPair]
  let d := G n (p s) - G n (u n)
  calc
    ‖trialWeakPhasePair d (v n)‖ ≤ ‖trialWeakPhasePair d‖ * ‖v n‖ :=
      (trialWeakPhasePair d).le_opNorm _
    _ ≤ (‖trialWeakPhasePair‖ * ‖d‖) * ‖v n‖ :=
      mul_le_mul_of_nonneg_right (trialWeakPhasePair.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖trialWeakPhasePair‖ * (D * (t n * B))) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hGrad hPairNorm) (hv n)
        (norm_nonneg _) (mul_nonneg hPairNorm (mul_nonneg hD (mul_nonneg (ht n).le hB)))
    _ = t n * K := by dsimp only [K]; ring

end QG.Scalar.Dynamics.Einstein
