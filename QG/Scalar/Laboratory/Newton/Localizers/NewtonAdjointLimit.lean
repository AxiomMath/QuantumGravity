import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! Weak-norm control of adjoints of strongly converging localizers. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg weakPair_self weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

private abbrev E := ↥freeSpace

/-- A weak adjoint to a contraction is a contraction in the same physical norm. -/
theorem newton_adjoint_contraction {M A : E →L[ℝ] E}
    (hPair : ∀ g v, trialWeakPhasePair (A g) v = trialWeakPhasePair g (M v))
    (hM : ∀ v, weakNorm (M v) ≤ weakNorm v) (g : E) :
    weakNorm (A g) ≤ weakNorm g := by
  have hSelf := hPair g (A g)
  rw [weakPair_self] at hSelf
  have hAbs := weakPair_abs g (M (A g))
  rw [← hSelf, abs_of_nonneg (by positivity)] at hAbs
  have hSq : weakNorm (A g) ^ 2 ≤ weakNorm g * weakNorm (A g) := by
    have hBound := mul_le_mul_of_nonneg_left (hM (A g)) (weakNorm_nonneg g)
    linarith only [hAbs, hBound]
  rcases (weakNorm_nonneg (A g)).eq_or_lt with hZero | hPos
  · rw [← hZero]
    exact weakNorm_nonneg g
  · exact (mul_le_mul_iff_left₀ hPos).mp (by simpa only [pow_two] using hSq)

/-- Strong convergence of the localizers to the identity and their weak-norm
contraction give weak-norm convergence of the adjoints on moving inputs. -/
theorem newton_adjoint_limit {M A : ℕ → E →L[ℝ] E}
    (hPair : ∀ n g v, trialWeakPhasePair (A n g) v = trialWeakPhasePair g (M n v))
    (hM : ∀ n v, weakNorm (M n v) ≤ weakNorm v)
    (hLim : ∀ v, Tendsto (fun n => M n v) atTop (𝓝 v))
    {g : ℕ → E} {g₀ : E} (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => weakNorm (A n (g n) - g₀)) atTop (𝓝 0) := by
  have hgH := weakHilbert.continuous.continuousAt.tendsto.comp hg
  have hMH := weakHilbert.continuous.continuousAt.tendsto.comp (hLim g₀)
  have hInner (n : ℕ) :
      ⟪weakHilbert (A n (g n)), weakHilbert g₀⟫_ℝ =
        ⟪weakHilbert (g n), weakHilbert (M n g₀)⟫_ℝ := by
    have h := hPair n (g n) g₀
    change 2 * ⟪weakHilbert (A n (g n)), weakHilbert g₀⟫_ℝ =
      2 * ⟪weakHilbert (g n), weakHilbert (M n g₀)⟫_ℝ at h
    linarith only [h]
  let B (n : ℕ) := weakNorm (g n) ^ 2 -
    2 * ⟪weakHilbert (g n), weakHilbert (M n g₀)⟫_ℝ + weakNorm g₀ ^ 2
  have hB : Tendsto B atTop (𝓝 0) := by
    have hZero : ‖weakHilbert g₀‖ ^ 2 -
        2 * ⟪weakHilbert g₀, weakHilbert g₀⟫_ℝ + ‖weakHilbert g₀‖ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [← hZero]
    exact
      ((hgH.norm.pow 2).sub ((hgH.inner hMH).const_mul 2)).add_const (‖weakHilbert g₀‖ ^ 2)
  have hSq : Tendsto (fun n => weakNorm (A n (g n) - g₀) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hB
    have hA := newton_adjoint_contraction (hPair n) (hM n) (g n)
    have hPow := pow_le_pow_left₀ (weakNorm_nonneg _) hA 2
    change ‖weakHilbert (A n (g n) - g₀)‖ ^ 2 ≤ B n
    rw [map_sub, norm_sub_sq_real, hInner n]
    exact add_le_add (sub_le_sub hPow (le_refl _)) (le_refl _)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (weakNorm_nonneg _)] using hSq.sqrt

end QG.Scalar.Laboratory
