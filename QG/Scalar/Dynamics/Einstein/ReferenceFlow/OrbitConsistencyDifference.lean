import QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalError
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! First variation consistency controls differences on shrinking segments. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open Scattering Geometry.Dirichlet
open QG.Scalar.Laboratory (NewtonFirstLimit newtonGradient)
open private weakHilbert weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- If first variations converge along every moving input and cofinal
reindexing, their limit also controls positive difference quotients in
bounded moving directions. -/
theorem orbit_consistency_difference {f : ℕ → E → ℝ} {x g : E} {a : ℝ}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ u : ℕ → E,
      Tendsto u atTop (𝓝 x) → NewtonFirstLimit u (f ∘ φ) a g)
    {u v : ℕ → E} {t : ℕ → ℝ} {B : ℝ} (hu : Tendsto u atTop (𝓝 x))
    (hv : ∀ n, ‖v n‖ ≤ B) (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => (f n (u n + t n • v n) - f n (u n)) / t n -
      trialWeakPhasePair g (v n)) atTop (𝓝 0) := by
  let p (n : ℕ) (s : ℝ) : E := u n + s • v n
  let G (n : ℕ) (s : ℝ) : E := newtonGradient (f n) (p n s)
  have hB : 0 ≤ B := (norm_nonneg (v 0)).trans (hv 0)
  let K := 2 * (‖weakHilbert‖ * B)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hUniform : ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) (t n),
      HasFDerivAt (f n) (trialWeakPhasePair (G n s)) (p n s) ∧
        |trialWeakPhasePair (G n s) (v n) - trialWeakPhasePair g (v n)| < ε := by
    apply orbit_uniform_select
    intro φ hφ s hs
    have hTop : Tendsto (fun n => t (φ n) * B) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using (ht₀.comp hφ).mul_const B
    have hShift : Tendsto (fun n => s n • v (φ n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hTop
      rw [norm_smul, Real.norm_of_nonneg (hs n).1]
      exact (mul_le_mul_of_nonneg_left (hv _) (hs n).1).trans
        (mul_le_mul_of_nonneg_right (hs n).2 hB)
    have hMove : Tendsto (fun n => p (φ n) (s n)) atTop (𝓝 x) := by
      simpa only [p, Function.comp_apply, add_zero] using (hu.comp hφ).add hShift
    have hFirst := h φ hφ (fun n => p (φ n) (s n)) hMove
    have hNorm : Tendsto (fun n => ‖weakHilbert (G (φ n) (s n) - g)‖) atTop (𝓝 0) := by
      simpa only [G, Function.comp_apply, map_sub, sub_self, norm_zero] using
        (hFirst.gradient.sub (tendsto_const_nhds (x := weakHilbert g))).norm
    have hErr : Tendsto (fun n => ‖weakHilbert (G (φ n) (s n) - g)‖ * K) atTop (𝓝 0) := by
      simpa only [zero_mul] using hNorm.mul_const K
    obtain ⟨n, hn, hRate⟩ := (hFirst.derivative.and (hErr.eventually_lt_const hε)).exists
    refine ⟨n, hn, ?_⟩
    have hPair := DFunLike.congr_fun (map_sub trialWeakPhasePair (G (φ n) (s n)) g) (v (φ n))
    change trialWeakPhasePair (G (φ n) (s n) - g) (v (φ n)) =
      trialWeakPhasePair (G (φ n) (s n)) (v (φ n)) - trialWeakPhasePair g (v (φ n)) at hPair
    rw [← hPair]
    have hTest : ‖weakHilbert (v (φ n))‖ ≤ ‖weakHilbert‖ * B :=
      (weakHilbert.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _))
    refine ((weakPair_abs _ _).trans ?_).trans_lt hRate
    calc
      _ ≤ 2 * (‖weakHilbert (G (φ n) (s n) - g)‖ * (‖weakHilbert‖ * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTest (norm_nonneg _)) (by norm_num)
      _ = _ := by dsimp only [K]; ring
  filter_upwards [hUniform] with n hn
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t n)) :
      HasDerivAt (fun r => f n (p n r)) (trialWeakPhasePair (G n s) (v n)) s := by
    have hPath : HasDerivAt (p n) (v n) s := by
      simpa only [p, one_smul] using ((hasDerivAt_id' s).smul_const (v n)).const_add (u n)
    exact (hn s hs).1.comp_hasDerivAt s hPath
  obtain ⟨s, hs, hSlope⟩ := exists_hasDerivAt_eq_slope (fun r => f n (p n r))
    (fun s => trialWeakPhasePair (G n s) (v n)) (ht n)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s ⟨hs.1.le, hs.2.le⟩)
  simp only [p, zero_smul, add_zero, sub_zero] at hSlope
  rw [Real.dist_eq, sub_zero, ← hSlope]
  exact (hn s ⟨hs.1.le, hs.2.le⟩).2

end QG.Scalar.Dynamics.Einstein
