import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! First differences on smooth energy chords with a weak Hessian bound. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add coordinates_smul lower_X x_add x_smul
  xNorm_add_le xNorm_smul xNorm_nonneg)
open QG.Scalar.Laboratory (NewtonKernelPair newtonGradient newtonPoint newton_point_eq)
open private weakNorm weakNorm_nonneg weakNorm_physical weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The weak Hessian bound on the smooth order-six ball suffices for first
difference consistency along bounded smooth directions in the half ball. -/
theorem orbit_consistency_weak {f : ℕ → E → ℝ} {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hp : ∀ n, NewtonKernelPair (f n)) (hg : ∀ n, ContDiff ℝ ∞ (newtonGradient (f n)))
    (hH : ∀ n {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ r → ∀ w,
      weakNorm (fderiv ℝ (newtonGradient (f n)) (newtonPoint y) w) ≤ D * weakNorm w)
    {u v : ℕ → Amp} {t : ℕ → ℝ} {B : ℝ}
    (hu : ∀ n, SmoothEnergy (u n) ∧ xNorm 6 (u n) ≤ r/2)
    (hv : ∀ n, SmoothEnergy (v n) ∧ xNorm 6 (v n) ≤ B)
    (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    let x n := newtonPoint (u n)
    let w n := newtonPoint (v n)
    Tendsto (fun n => (f n (x n + t n • w n) - f n (x n)) / t n -
      trialWeakPhasePair (newtonGradient (f n) (x n)) (w n)) atTop (𝓝 0) := by
  intro x w
  have hB : 0 ≤ B := (xNorm_nonneg 6 (v 0)).trans (hv 0).2
  let K := 2 * ((D * B) * B)
  have hRate : Tendsto (fun n => t n * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht₀.mul_const K
  have hSmall : ∀ᶠ n in atTop, t n * B ≤ r/2 :=
    (ht₀.mul_const B).eventually_le_const (by simpa only [zero_mul] using half_pos hr)
  refine squeeze_zero_norm' ?_ hRate
  filter_upwards [hSmall] with n hn
  let y (s : ℝ) := u n + s • v n
  let p (s : ℝ) := x n + s • w n
  let G := newtonGradient (f n)
  have hSmooth (s : ℝ) : SmoothEnergy (y s) :=
    fun m => x_add ((hu n).1 m) (x_smul s ((hv n).1 m))
  have hPoint (s : ℝ) : newtonPoint (y s) = p s := by
    simp only [y, p, x, w, newtonPoint,
      coordinates_add ((hu n).1 2) (x_smul s ((hv n).1 2)),
      coordinates_smul s ((hv n).1 2), map_add, map_smul]
  have hBall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t n)) : xNorm 6 (y s) ≤ r := by
    have hStep : xNorm 6 (s • v n) ≤ t n * B := by
      rw [xNorm_smul s ((hv n).1 6), abs_of_nonneg hs.1]
      exact mul_le_mul hs.2 (hv n).2 (xNorm_nonneg 6 (v n)) (ht n).le
    exact (xNorm_add_le ((hu n).1 6) (x_smul s ((hv n).1 6))).trans
      ((add_le_add (hu n).2 hStep).trans (by linarith only [hn]))
  have hw : weakNorm (w n) ≤ B := by
    change weakNorm (newtonPoint (v n)) ≤ B
    rw [newton_point_eq ((hv n).1 2), weakNorm_physical, ← xNorm_zero_eq_normAmp]
    exact (lower_X (by decide : 0 ≤ 6) ((hv n).1 6)).2.trans (hv n).2
  have hPath (s : ℝ) : HasDerivAt p (w n) s := by
    simpa only [p, one_smul] using ((hasDerivAt_id' s).smul_const (w n)).const_add (x n)
  let ψ (s : ℝ) := trialWeakPhasePair (G (p s)) (w n)
  have hd (s : ℝ) : HasDerivAt (fun q => f n (p q)) (ψ s) s :=
    (hp n (p s)).comp_hasDerivAt s (hPath s)
  obtain ⟨s, hs, hSlope⟩ := exists_hasDerivAt_eq_slope (fun q => f n (p q)) ψ (ht n)
    (fun q _ => (hd q).continuousAt.continuousWithinAt) (fun q _ => hd q)
  have hFirst : ψ s = (f n (x n + t n • w n) - f n (x n)) / t n := by
    simpa only [p, zero_smul, add_zero, sub_zero] using hSlope
  let H (q : ℝ) := fderiv ℝ G (p q) (w n)
  let P := trialWeakPhasePair.flip (w n)
  have hψ (q : ℝ) : HasDerivAt ψ (P (H q)) q := by
    have hG : HasDerivAt (fun a => G (p a)) (H q) q :=
      ((hg n).differentiable (by simp) (p q)).hasFDerivAt.comp_hasDerivAt q (hPath q)
    exact P.hasFDerivAt.comp_hasDerivAt q hG
  obtain ⟨q, hq, hSlope'⟩ := exists_hasDerivAt_eq_slope ψ (fun a => P (H a)) hs.1
    (fun a _ => (hψ a).continuousAt.continuousWithinAt) (fun a _ => hψ a)
  have hSecond : ψ s - ψ 0 = P (H q) * s := by
    exact ((eq_div_iff hs.1.ne').mp (by simpa only [sub_zero] using hSlope')).symm
  have hChord : q ∈ Icc (0 : ℝ) (t n) := ⟨hq.1.le, (hq.2.trans hs.2).le⟩
  have hWeak : weakNorm (H q) ≤ D * B := by
    have h := hH n (hSmooth q) (hBall q hChord) (w n)
    rw [hPoint q] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw hD)
  have hPair : |P (H q)| ≤ K :=
    (weakPair_abs (H q) (w n)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hWeak hw (weakNorm_nonneg _) (mul_nonneg hD hB)) (by norm_num))
  have hZero : ψ 0 = trialWeakPhasePair (G (x n)) (w n) := by
    simp only [ψ, p, zero_smul, add_zero]
  change ‖(f n (x n + t n • w n) - f n (x n)) / t n -
    trialWeakPhasePair (G (x n)) (w n)‖ ≤ _
  rw [← hFirst, ← hZero, hSecond, Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
  rw [mul_comm]
  exact mul_le_mul hs.2.le hPair (abs_nonneg _) (ht n).le

end QG.Scalar.Dynamics.Einstein
